let ROWS = 4, COLS = 4;
let grid = [];          // true grid: {pit, wumpus, gold}
let agentR = 0, agentC = 0;
let agentAlive = true;
let goldGrabbed = false;
let hasArrow = true;
let wumpusAlive = true;
let wumpusPos = null;
let running = false;
let runInterval = null;
let totalSteps = 0;
let totalInferSteps = 0;

// Agent knowledge state per cell
// State: 'unknown' | 'safe' | 'danger' | 'possible-danger'
let cellState = [];
let visited = new Set();
let percepts = {};       // r,c -> {stench, breeze, glitter}

// ─── Knowledge Base ──────────────────────────────────────────────────────────
// CNF clauses stored as arrays of literals
// Literal: positive "P_r_c" or negative "~P_r_c"
let KB = [];
let propositions = new Set(); // all known proposition names

function kbTell(clause) {
  // clause: array of literal strings
  if (!clause || clause.length === 0) return;
  // Avoid duplicate unit clauses
  if (clause.length === 1) {
    if (KB.some(c => c.length === 1 && c[0] === clause[0])) return;
  }
  KB.push(clause);
  clause.forEach(lit => propositions.add(lit.replace(/^~/,'')));
  totalInferSteps++;
  updateMetrics();
  logKB(`TELL: ${clause.join(' ∨ ')}`, 'tell');
  updateKBViewer();
}

function kbRetract(literal) {
  // Remove all clauses containing a specific literal (for wumpus death)
  KB = KB.filter(c => !c.includes(literal));
  updateKBViewer();
}

// Ask the KB if a query (single literal) is entailed via Resolution Refutation
function kbAsk(queryLiteral) {
  // Negate the query and add to KB copy, then check for contradiction
  const negQuery = negate(queryLiteral);
  const testKB = [...KB.map(c => [...c]), [negQuery]];
  
  const result = resolution(testKB);
  totalInferSteps += result.steps;
  updateMetrics();
  logKB(`ASK: ⊨ ${queryLiteral} ? → ${result.entailed ? 'YES ✓' : 'NO ✗'}`, result.entailed ? 'ask' : 'infer');
  logResolution(result.trace);
  return result.entailed;
}

function negate(literal) {
  return literal.startsWith('~') ? literal.slice(1) : '~' + literal;
}

// ─── Resolution Algorithm (CNF) ─────────────────────────────────────────────
function resolution(clauses) {
  let clauseSet = clauses.map(c => [...new Set(c)]);
  let steps = 0;
  let trace = [];
  const MAX_ITER = 300;
  
  while (steps < MAX_ITER) {
    let newClauses = [];
    let found = false;
    
    for (let i = 0; i < clauseSet.length; i++) {
      for (let j = i + 1; j < clauseSet.length; j++) {
        const resolvents = resolve(clauseSet[i], clauseSet[j]);
        steps++;
        
        for (const r of resolvents) {
          if (r.length === 0) {
            // Empty clause — contradiction found!
            trace.push(`Step ${steps}: Resolved {${clauseSet[i].join('∨')}} ⊕ {${clauseSet[j].join('∨')}} → ∅ (CONTRADICTION)`);
            return { entailed: true, steps, trace };
          }
          const key = [...r].sort().join(',');
          if (!clauseSet.some(c => c.length === r.length && [...r].sort().join(',') === [...c].sort().join(','))) {
            if (!newClauses.some(c => c.length === r.length && [...r].sort().join(',') === [...c].sort().join(','))) {
              newClauses.push(r);
              if (trace.length < 8) {
                trace.push(`Step ${steps}: {${clauseSet[i].join('∨')}} ⊕ {${clauseSet[j].join('∨')}} → {${r.join('∨')}}`);
              }
              found = true;
            }
          }
        }
      }
    }
    
    if (!found) break;
    clauseSet = [...clauseSet, ...newClauses];
  }
  
  return { entailed: false, steps, trace };
}

function resolve(c1, c2) {
  const resolvents = [];
  for (const lit of c1) {
    const neg = negate(lit);
    if (c2.includes(neg)) {
      const resolvent = [
        ...c1.filter(l => l !== lit),
        ...c2.filter(l => l !== neg)
      ];
      const unique = [...new Set(resolvent)];
      // Check for tautology (contains p and ~p)
      const isTautology = unique.some(l => unique.includes(negate(l)));
      if (!isTautology) {
        resolvents.push(unique);
      }
    }
  }
  return resolvents;
}

// ─── World Generation ────────────────────────────────────────────────────────
function generateWorld(rows, cols, pitProb) {
  const w = Array.from({length: rows}, () =>
    Array.from({length: cols}, () => ({ pit: false, wumpus: false, gold: false }))
  );
  // Place wumpus (not at start)
  let wr, wc;
  do {
    wr = Math.floor(Math.random() * rows);
    wc = Math.floor(Math.random() * cols);
  } while (wr === 0 && wc === 0);
  w[wr][wc].wumpus = true;
  wumpusPos = [wr, wc];

  // Place gold
  let gr, gc;
  do {
    gr = Math.floor(Math.random() * rows);
    gc = Math.floor(Math.random() * cols);
  } while (gr === 0 && gc === 0);
  w[gr][gc].gold = true;

  // Place pits
  for (let r = 0; r < rows; r++) {
    for (let c = 0; c < cols; c++) {
      if (r === 0 && c === 0) continue;
      if (w[r][c].wumpus || w[r][c].gold) continue;
      if (Math.random() < pitProb / 100) w[r][c].pit = true;
    }
  }
  return w;
}

// ─── Percept Computation ─────────────────────────────────────────────────────
function getPercepts(r, c) {
  const neighbors = getAdjacentCells(r, c);
  let stench = false, breeze = false, glitter = false;
  for (const [nr, nc] of neighbors) {
    if (grid[nr][nc].wumpus && wumpusAlive) stench = true;
    if (grid[nr][nc].pit) breeze = true;
  }
  if (grid[r][c].gold && !goldGrabbed) glitter = true;
  return { stench, breeze, glitter };
}

function getAdjacentCells(r, c) {
  const adj = [];
  if (r > 0) adj.push([r-1, c]);
  if (r < ROWS-1) adj.push([r+1, c]);
  if (c > 0) adj.push([r, c-1]);
  if (c < COLS-1) adj.push([r, c+1]);
  return adj;
}

// ─── KB Update on new percept ────────────────────────────────────────────────
function updateKBWithPercepts(r, c, perc) {
  const key = `${r}_${c}`;
  percepts[key] = perc;
  const adj = getAdjacentCells(r, c);

  // The current cell is definitely safe
  kbTell([`~P_${r}_${c}`]);
  kbTell([`~W_${r}_${c}`]);

  if (!perc.breeze) {
    // No breeze → no pit in any adjacent cell
    for (const [nr, nc] of adj) {
      kbTell([`~P_${nr}_${nc}`]);
      markSafe(nr, nc);
    }
    // Tell KB: B_{r,c} ↔ (P_adj1 ∨ P_adj2 ...)
    // Since ~B, we get ~P for each neighbor (already done above)
    // Also add the biconditional as implications
    const pitLits = adj.map(([nr,nc]) => `P_${nr}_${nc}`);
    // ~B_{r,c} → ~P for each (already added as unit clauses)
  } else {
    // Breeze → at least one adjacent pit exists
    const pitLits = adj.map(([nr,nc]) => `P_${nr}_${nc}`);
    kbTell(pitLits); // B_{r,c} ⇒ P_adj1 ∨ P_adj2 ∨ ...
    // Mark unvisited neighbors as possible danger
    for (const [nr,nc] of adj) {
      if (!visited.has(`${nr}_${nc}`) && cellState[nr][nc] === 'unknown') {
        cellState[nr][nc] = 'possible-danger';
      }
    }
  }

  if (!perc.stench) {
    for (const [nr, nc] of adj) {
      kbTell([`~W_${nr}_${nc}`]);
      // If also no pit confirmed, mark safe
      if (cellState[nr][nc] !== 'danger') markSafe(nr, nc);
    }
  } else {
    if (wumpusAlive) {
      const wLits = adj.map(([nr,nc]) => `W_${nr}_${nc}`);
      kbTell(wLits); // at least one adjacent wumpus
      for (const [nr,nc] of adj) {
        if (!visited.has(`${nr}_${nc}`) && cellState[nr][nc] === 'unknown') {
          cellState[nr][nc] = 'possible-danger';
        }
      }
    }
  }
}

function markSafe(r, c) {
  if (cellState[r][c] !== 'danger') {
    cellState[r][c] = 'safe';
  }
}

// ─── Agent Logic ─────────────────────────────────────────────────────────────
let frontier = []; // cells to explore
let path = [];     // current path

function agentStep() {
  if (!agentAlive || goldGrabbed) return;
  
  const r = agentR, c = agentC;
  const key = `${r}_${c}`;
  
  // Mark current as visited
  if (!visited.has(key)) {
    visited.add(key);
    totalSteps++;
    updateMetrics();
  }

  // Check current cell for hazards
  if (grid[r][c].pit && !visited.has(key+'_checked')) {
    endGame('lose', 'Fell into a pit! 💀');
    return;
  }
  if (grid[r][c].wumpus && wumpusAlive) {
    endGame('lose', 'Eaten by the Wumpus! 🐉');
    return;
  }
  
  // Get and process percepts
  const perc = getPercepts(r, c);
  updateKBWithPercepts(r, c, perc);
  updatePerceptDisplay(perc);
  
  // Grab gold if present
  if (perc.glitter) {
    goldGrabbed = true;
    logKB('GRAB: Gold collected! Episode success.', 'ask');
    endGame('win', 'Gold found! The agent succeeded! 🏆');
    return;
  }
  
  // Try to shoot wumpus if stench and has arrow
  if (perc.stench && hasArrow && wumpusAlive) {
    tryShootWumpus(r, c);
  }
  
  // Use resolution to find a provably safe unvisited cell to move to
  const nextCell = chooseNextCell(r, c);
  
  if (nextCell === null) {
    logKB('STUCK: No safe move available. Agent retreats.', 'danger');
    setStatus('Agent is stuck — no provably safe unvisited cells.', 'alert');
    stopRun();
    return;
  }

  // Move agent
  agentR = nextCell[0];
  agentC = nextCell[1];
  setStatus(`Agent moved to (${agentR},${agentC}). Resolving...`, 'info');
  renderGrid();
  updateMetrics();
  
  // Check if new cell is hazardous (agent may step into explored cell)
  if (grid[agentR][agentC].pit) {
    renderGrid();
    setTimeout(() => endGame('lose', 'Fell into a pit! 💀'), 300);
    return;
  }
  if (grid[agentR][agentC].wumpus && wumpusAlive) {
    renderGrid();
    setTimeout(() => endGame('lose', 'Eaten by the Wumpus! 🐉'), 300);
    return;
  }
}

function chooseNextCell(r, c) {
  // Priority 1: Known safe unvisited adjacent cells (KB-proven)
  const adj = getAdjacentCells(r, c);
  
  // Check each adjacent cell with resolution
  const safeMoves = [];
  const unknownMoves = [];
  
  for (const [nr, nc] of adj) {
    const nkey = `${nr}_${nc}`;
    if (visited.has(nkey)) continue;
    
    // Ask KB: is this cell safe from pit?
    const noPit = kbAsk(`~P_${nr}_${nc}`);
    const noWumpus = kbAsk(`~W_${nr}_${nc}`);
    
    if (noPit && noWumpus) {
      safeMoves.push([nr, nc]);
      markSafe(nr, nc);
      logKB(`KB proved (${nr},${nc}) is SAFE`, 'ask');
    } else if (cellState[nr][nc] === 'unknown') {
      unknownMoves.push([nr, nc]);
    }
  }
  
  if (safeMoves.length > 0) {
    // Choose safe move closest to unexplored territory
    return safeMoves[0];
  }
  
  // Priority 2: BFS to find a known-safe unvisited cell from any visited cell
  const globalSafe = findGlobalSafeMove();
  if (globalSafe) {
    // pathfind to it
    return pathStep(r, c, globalSafe);
  }
  
  return null;
}

function findGlobalSafeMove() {
  // Find any unvisited cell that KB has proven safe
  for (let r = 0; r < ROWS; r++) {
    for (let c = 0; c < COLS; c++) {
      if (!visited.has(`${r}_${c}`) && cellState[r][c] === 'safe') {
        return [r, c];
      }
    }
  }
  return null;
}

function pathStep(fromR, fromC, target) {
  // BFS over visited + safe cells to find next step toward target
  const [tr, tc] = target;
  const queue = [[fromR, fromC, []]];
  const seen = new Set([`${fromR}_${fromC}`]);
  
  while (queue.length > 0) {
    const [r, c, path] = queue.shift();
    const adj = getAdjacentCells(r, c);
    for (const [nr, nc] of adj) {
      const k = `${nr}_${nc}`;
      if (seen.has(k)) continue;
      seen.add(k);
      const newPath = [...path, [nr, nc]];
      if (nr === tr && nc === tc) {
        return newPath[0]; // first step
      }
      if (visited.has(k) || cellState[nr][nc] === 'safe') {
        queue.push([nr, nc, newPath]);
      }
    }
  }
  return null;
}

function tryShootWumpus(r, c) {
  // Check if we know wumpus location via KB entailment
  if (!wumpusPos) return;
  const [wr, wc] = wumpusPos;
  const adj = getAdjacentCells(r, c).map(([r,c]) => `${r}_${c}`);
  
  // Ask KB if wumpus is in a specific adjacent cell
  for (const [nr, nc] of getAdjacentCells(r, c)) {
    const wumpusHere = kbAsk(`W_${nr}_${nc}`);
    if (wumpusHere) {
      hasArrow = false;
      wumpusAlive = false;
      grid[wr][wc].wumpus = false;
      kbRetract(`W_${nr}_${nc}`);
      kbTell([`~W_${nr}_${nc}`]);
      // Update all cells that might now be safe from wumpus
      for (let r2 = 0; r2 < ROWS; r2++) {
        for (let c2 = 0; c2 < COLS; c2++) {
          kbTell([`~W_${r2}_${c2}`]);
        }
      }
      logKB(`SHOOT: Arrow hit Wumpus at (${nr},${nc})! Wumpus is dead. 💀`, 'ask');
      setStatus('Wumpus slain! Screech heard.', 'info');
      updatePerceptDisplay({...percepts[`${r}_${c}`], scream: true});
      document.getElementById('p-scream').classList.add('active-stench');
      break;
    }
  }
}

// ─── Game Init / Reset ───────────────────────────────────────────────────────
function initGame() {
  ROWS = Math.min(8, Math.max(3, parseInt(document.getElementById('rows-input').value) || 4));
  COLS = Math.min(8, Math.max(3, parseInt(document.getElementById('cols-input').value) || 4));
  const pitProb = parseInt(document.getElementById('pit-prob').value) || 20;

  stopRun();
  KB = [];
  propositions = new Set();
  agentR = 0; agentC = 0;
  agentAlive = true;
  goldGrabbed = false;
  hasArrow = true;
  wumpusAlive = true;
  wumpusPos = null;
  totalSteps = 0;
  totalInferSteps = 0;
  visited = new Set();
  percepts = {};
  frontier = [];

  // Initialize cell states
  cellState = Array.from({length: ROWS}, () => Array(COLS).fill('unknown'));
  cellState[0][0] = 'safe'; // start is always safe

  grid = generateWorld(ROWS, COLS, pitProb);

  // Tell KB that start is safe
  kbTell([`~P_0_0`]);
  kbTell([`~W_0_0`]);

  clearLogs();
  logKB(`Episode started: ${ROWS}×${COLS} grid, ${pitProb}% pit probability`, 'info');
  logKB('Agent at (0,0) — start cell is always safe.', 'info');
  setStatus(`Agent at (0,0). Ready to explore ${ROWS}×${COLS} grid.`, 'info');
  
  renderGrid();
  updateMetrics();
  
  // Process start cell immediately
  const startPerc = getPercepts(0, 0);
  updateKBWithPercepts(0, 0, startPerc);
  updatePerceptDisplay(startPerc);
  visited.add('0_0');
  renderGrid();
  updateMetrics();
}

function resetAgent() {
  stopRun();
  agentR = 0; agentC = 0;
  agentAlive = true;
  goldGrabbed = false;
  hasArrow = true;
  // Don't regenerate world, just reset agent position
  logKB('Agent reset to (0,0).', 'info');
  setStatus('Agent reset to start position.', 'info');
  renderGrid();
}

// ─── Run / Stop ──────────────────────────────────────────────────────────────
function toggleRun() {
  if (running) {
    stopRun();
  } else {
    startRun();
  }
}

function startRun() {
  if (!agentAlive || goldGrabbed) return;
  if (grid.length === 0) { initGame(); return; }
  running = true;
  document.getElementById('run-btn').textContent = '⏸ Pause Agent';
  const speed = parseInt(document.getElementById('speed-slider').value) || 600;
  runInterval = setInterval(() => {
    if (!agentAlive || goldGrabbed) { stopRun(); return; }
    agentStep();
  }, speed);
}

function stopRun() {
  running = false;
  document.getElementById('run-btn').textContent = '▶ Run Agent';
  if (runInterval) { clearInterval(runInterval); runInterval = null; }
}

function stepAgent() {
  if (grid.length === 0) { initGame(); return; }
  if (!agentAlive || goldGrabbed) return;
  agentStep();
}

// ─── Rendering ───────────────────────────────────────────────────────────────
function renderGrid() {
  const container = document.getElementById('grid');
  const cellSize = ROWS <= 4 && COLS <= 4 ? 'lg' : (ROWS <= 6 ? 'md' : 'sm');
  const sizePx = cellSize === 'lg' ? 90 : (cellSize === 'md' ? 72 : 50);
  
  container.style.gridTemplateColumns = `repeat(${COLS}, ${sizePx}px)`;
  container.innerHTML = '';

  for (let r = 0; r < ROWS; r++) {
    for (let c = 0; c < COLS; c++) {
      const cell = document.createElement('div');
      cell.className = 'cell';
      cell.dataset.size = cellSize;
      cell.style.width = sizePx + 'px';
      cell.style.height = sizePx + 'px';

      const isAgent = (r === agentR && c === agentC);
      const isVisited = visited.has(`${r}_${c}`);
      const state = cellState[r][c];
      
      // Determine cell class
      if (isAgent) {
        cell.classList.add('agent-here');
      } else if (state === 'danger') {
        cell.classList.add('danger');
      } else if (state === 'safe' && isVisited) {
        cell.classList.add('visited');
      } else if (state === 'safe') {
        cell.classList.add('safe');
      } else if (state === 'possible-danger') {
        cell.classList.add('possible-danger');
      } else if (isVisited) {
        cell.classList.add('visited');
      } else {
        cell.classList.add('unknown');
      }

      if (r === 0 && c === 0) cell.classList.add('start');

      // Show actual hazards only for visited/confirmed danger cells
      let icon = '';
      let showReality = isVisited || state === 'danger';
      
      if (isAgent) {
        icon = '🤖';
      } else if (showReality || state === 'danger') {
        if (grid[r][c].pit && state === 'danger') icon = '🕳️';
        else if (grid[r][c].wumpus && !wumpusAlive && state === 'danger') icon = '💀';
        else if (grid[r][c].wumpus && wumpusAlive && state === 'danger') icon = '🐉';
        else if (grid[r][c].gold && !goldGrabbed && isVisited) icon = '💎';
        else if (isVisited && !isAgent) icon = '·';
      } else {
        icon = '?';
      }
      
      // Percept indicators
      const perc = percepts[`${r}_${c}`];
      
      const iconEl = document.createElement('div');
      iconEl.className = 'cell-icon';
      iconEl.textContent = icon;
      
      const coordEl = document.createElement('div');
      coordEl.className = 'cell-coord';
      coordEl.textContent = `(${r},${c})`;
      
      cell.appendChild(iconEl);
      cell.appendChild(coordEl);

      if (perc) {
        const pEl = document.createElement('div');
        pEl.className = 'cell-percept';
        if (perc.stench) pEl.textContent += '〜';
        if (perc.breeze) pEl.textContent += '≋';
        if (perc.glitter) pEl.textContent += '★';
        cell.appendChild(pEl);
      }

      // KB label
      const kbEl = document.createElement('div');
      kbEl.className = 'cell-kb-label';
      if (state === 'safe' && !isVisited) kbEl.textContent = '✓';
      else if (state === 'possible-danger') kbEl.textContent = '?';
      cell.appendChild(kbEl);

      // Tooltip
      cell.title = `(${r},${c}) | State: ${state} | ${isVisited ? 'Visited' : 'Unvisited'}`;
      cell.addEventListener('click', () => showCellInfo(r, c));

      container.appendChild(cell);
    }
  }
}

// ─── UI Updates ───────────────────────────────────────────────────────────────
function updatePerceptDisplay(perc) {
  const ids = ['p-stench','p-breeze','p-glitter'];
  const classes = ['active-stench','active-breeze','active-gold'];
  const checks = [perc.stench, perc.breeze, perc.glitter];
  for (let i = 0; i < ids.length; i++) {
    const el = document.getElementById(ids[i]);
    el.classList.toggle(classes[i], !!checks[i]);
  }
}

function updateMetrics() {
  document.getElementById('m-steps').textContent = totalSteps;
  document.getElementById('m-infer').textContent = totalInferSteps;
  document.getElementById('m-visited').textContent = visited.size;
  document.getElementById('m-kb').textContent = KB.length;
  let safe = 0, danger = 0;
  for (let r = 0; r < ROWS; r++) for (let c = 0; c < COLS; c++) {
    if (cellState[r][c] === 'safe') safe++;
    if (cellState[r][c] === 'danger') danger++;
  }
  document.getElementById('m-safe').textContent = safe;
  document.getElementById('m-danger').textContent = danger;
}

function setStatus(msg, type = '') {
  const el = document.getElementById('status-bar');
  el.textContent = msg;
  el.className = type ? type : '';
}

function logKB(msg, type = 'info') {
  const log = document.getElementById('kb-log');
  const entry = document.createElement('div');
  entry.className = `kb-entry ${type}`;
  entry.textContent = msg;
  log.appendChild(entry);
  log.scrollTop = log.scrollHeight;
}

function logResolution(trace) {
  const log = document.getElementById('step-log');
  for (const t of trace) {
    const entry = document.createElement('div');
    entry.className = 'step-entry';
    entry.innerHTML = t.replace(/Step (\d+)/, '<span>Step $1</span>');
    log.appendChild(entry);
  }
  log.scrollTop = log.scrollHeight;
}

function clearLogs() {
  document.getElementById('kb-log').innerHTML = '';
  document.getElementById('step-log').innerHTML = '';
}

function updateKBViewer() {
  const viewer = document.getElementById('kb-viewer');
  if (KB.length === 0) { viewer.textContent = 'No clauses yet.'; return; }
  const show = KB.slice(-20).map(c => `{${c.join(' ∨ ')}}`).join('\n');
  viewer.textContent = show;
}

function showCellInfo(r, c) {
  const state = cellState[r][c];
  const isV = visited.has(`${r}_${c}`);
  const perc = percepts[`${r}_${c}`] || {};
  logKB(`INSPECT (${r},${c}): state=${state}, visited=${isV}, stench=${perc.stench||false}, breeze=${perc.breeze||false}`, 'info');
}

// ─── Game End ────────────────────────────────────────────────────────────────
function endGame(type, msg) {
  stopRun();
  agentAlive = (type === 'win');
  goldGrabbed = (type === 'win');
  
  // Reveal full grid
  for (let r = 0; r < ROWS; r++) for (let c = 0; c < COLS; c++) {
    if (grid[r][c].pit || grid[r][c].wumpus) cellState[r][c] = 'danger';
  }
  renderGrid();
  
  setStatus(msg, type === 'win' ? 'success' : 'alert');
  
  const modal = document.getElementById('modal');
  const overlay = document.getElementById('modal-overlay');
  modal.className = `modal ${type === 'win' ? 'win' : 'lose'}`;
  document.getElementById('modal-title').textContent = type === 'win' ? '🏆 Victory!' : '💀 Game Over';
  document.getElementById('modal-msg').textContent = msg;
  document.getElementById('modal-stats').innerHTML = `
    <div class="modal-stat"><strong>${totalSteps}</strong>Agent Steps</div>
    <div class="modal-stat"><strong>${totalInferSteps}</strong>Inference Steps</div>
    <div class="modal-stat"><strong>${visited.size}</strong>Cells Explored</div>
    <div class="modal-stat"><strong>${KB.length}</strong>KB Clauses</div>
  `;
  overlay.classList.add('show');
}

function closeModal() {
  document.getElementById('modal-overlay').classList.remove('show');
}

// ─── Speed / Pit Prob sliders ────────────────────────────────────────────────
document.getElementById('speed-slider').addEventListener('input', function() {
  document.getElementById('speed-val').textContent = this.value;
  if (running) { stopRun(); startRun(); }
});
document.getElementById('pit-prob').addEventListener('input', function() {
  document.getElementById('pit-prob-val').textContent = this.value + '%';
});

// ─── Init ─────────────────────────────────────────────────────────────────────
initGame();