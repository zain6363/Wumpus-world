"""
Wumpus World Knowledge-Based Agent — Flask Server
===================================================
Serves the static HTML/CSS/JS frontend and provides
optional REST API endpoints for server-side KB operations.

Install dependencies:
    pip install flask flask-cors

Run:
    python server.py
    Then open http://localhost:5000
"""

from flask import Flask, jsonify, request, send_from_directory
from flask_cors import CORS
import os
import json
import random
import itertools

app = Flask(__name__, static_folder=".", static_url_path="")
CORS(app)

# ─── Serve Frontend ───────────────────────────────────────────────────────────

@app.route("/")
def index():
    """Serve the main Wumpus World HTML application."""
    return send_from_directory(".", "index.html")


# ─── World Generation API ────────────────────────────────────────────────────

@app.route("/api/generate-world", methods=["POST"])
def generate_world():
    """
    Generate a new Wumpus World grid.

    Request body (JSON):
        rows      (int)   : number of rows (3–8)
        cols      (int)   : number of columns (3–8)
        pit_prob  (float) : probability a cell contains a pit (0.0–1.0)

    Response (JSON):
        grid      ([[cell]])  : 2D array of cell objects
        wumpus_pos ([r, c])   : wumpus location
        gold_pos   ([r, c])   : gold location
        pit_count  (int)      : total number of pits
    """
    data = request.get_json(force=True) or {}
    rows = max(3, min(8, int(data.get("rows", 4))))
    cols = max(3, min(8, int(data.get("cols", 4))))
    pit_prob = max(0.05, min(0.45, float(data.get("pit_prob", 0.20))))

    grid = [[{"pit": False, "wumpus": False, "gold": False}
             for _ in range(cols)] for _ in range(rows)]

    # Place Wumpus (not at start [0,0])
    while True:
        wr, wc = random.randint(0, rows - 1), random.randint(0, cols - 1)
        if not (wr == 0 and wc == 0):
            break
    grid[wr][wc]["wumpus"] = True

    # Place Gold (not at start)
    while True:
        gr, gc = random.randint(0, rows - 1), random.randint(0, cols - 1)
        if not (gr == 0 and gc == 0):
            break
    grid[gr][gc]["gold"] = True

    # Place Pits
    pit_count = 0
    for r in range(rows):
        for c in range(cols):
            if r == 0 and c == 0:
                continue
            if grid[r][c]["wumpus"] or grid[r][c]["gold"]:
                continue
            if random.random() < pit_prob:
                grid[r][c]["pit"] = True
                pit_count += 1

    return jsonify({
        "grid": grid,
        "wumpus_pos": [wr, wc],
        "gold_pos": [gr, gc],
        "pit_count": pit_count,
        "rows": rows,
        "cols": cols
    })


# ─── Resolution Refutation API ───────────────────────────────────────────────

@app.route("/api/resolution", methods=["POST"])
def resolution_endpoint():
    """
    Perform Resolution Refutation on a CNF knowledge base.

    Request body (JSON):
        kb      ([[str]]) : list of clauses, each clause is a list of literals
                            e.g. [["P_1_2", "~P_2_1"], ["~P_0_1"]]
        query   (str)     : literal to prove, e.g. "~P_1_2"

    Response (JSON):
        entailed  (bool)  : whether KB ⊨ query
        steps     (int)   : number of resolution steps performed
        trace     ([str]) : human-readable resolution trace
        new_clauses (int) : number of new clauses generated
    """
    data = request.get_json(force=True) or {}
    kb_raw = data.get("kb", [])
    query = data.get("query", "")

    if not query:
        return jsonify({"error": "Missing 'query' field"}), 400

    # Negate the query and add to working KB
    negated = negate_literal(query)
    working_kb = [list(clause) for clause in kb_raw]
    working_kb.append([negated])

    result = resolution_algorithm(working_kb)

    return jsonify({
        "entailed": result["entailed"],
        "steps": result["steps"],
        "trace": result["trace"],
        "new_clauses": result["new_clauses"]
    })


def negate_literal(literal: str) -> str:
    """Return the negation of a propositional literal."""
    if literal.startswith("~"):
        return literal[1:]
    return "~" + literal


def resolve_clauses(c1: list, c2: list) -> list:
    """
    Resolve two CNF clauses. Returns a list of all possible resolvents
    (excluding tautologies).
    """
    resolvents = []
    for lit in c1:
        neg = negate_literal(lit)
        if neg in c2:
            resolvent = list(set(c1) - {lit}) + list(set(c2) - {neg})
            unique = list(set(resolvent))
            # Tautology check: if literal and its negation both present
            is_tautology = any(negate_literal(l) in unique for l in unique)
            if not is_tautology:
                resolvents.append(unique)
    return resolvents


def clause_key(clause: list) -> str:
    return ",".join(sorted(clause))


def resolution_algorithm(clauses: list, max_iter: int = 500) -> dict:
    """
    Resolution refutation algorithm (CNF).

    Attempts to derive the empty clause from the given set of clauses.
    Returns a dict with keys: entailed, steps, trace, new_clauses.
    """
    clause_set = [list(set(c)) for c in clauses]
    seen_keys = set(clause_key(c) for c in clause_set)
    steps = 0
    new_clauses_count = 0
    trace = []

    for _ in range(max_iter):
        new = []
        pairs = list(itertools.combinations(range(len(clause_set)), 2))

        for i, j in pairs:
            c1, c2 = clause_set[i], clause_set[j]
            resolvents = resolve_clauses(c1, c2)
            steps += 1

            for r in resolvents:
                if len(r) == 0:
                    # Empty clause — contradiction found
                    trace.append(
                        f"Step {steps}: {{{' ∨ '.join(c1)}}} ⊕ "
                        f"{{{' ∨ '.join(c2)}}} → ∅ (CONTRADICTION — entailed)"
                    )
                    return {
                        "entailed": True,
                        "steps": steps,
                        "trace": trace,
                        "new_clauses": new_clauses_count
                    }

                key = clause_key(r)
                if key not in seen_keys:
                    new.append(r)
                    seen_keys.add(key)
                    new_clauses_count += 1
                    if len(trace) < 10:
                        trace.append(
                            f"Step {steps}: {{{' ∨ '.join(c1)}}} ⊕ "
                            f"{{{' ∨ '.join(c2)}}} → {{{' ∨ '.join(r)}}}"
                        )

        if not new:
            # No new clauses — query not entailed
            break

        clause_set.extend(new)

    return {
        "entailed": False,
        "steps": steps,
        "trace": trace,
        "new_clauses": new_clauses_count
    }


# ─── KB Management API ───────────────────────────────────────────────────────

@app.route("/api/kb/tell", methods=["POST"])
def kb_tell():
    """
    Add a clause to the server-side KB session.
    (Stateless in this implementation — client manages KB state.)

    Request body (JSON):
        clause ([str]) : list of literals forming a disjunction

    Response (JSON):
        success (bool)
        clause  ([str])
    """
    data = request.get_json(force=True) or {}
    clause = data.get("clause", [])
    if not isinstance(clause, list) or not clause:
        return jsonify({"error": "Invalid clause"}), 400
    return jsonify({"success": True, "clause": clause})


@app.route("/api/percepts", methods=["POST"])
def compute_percepts():
    """
    Compute percepts at a given position in a world grid.

    Request body (JSON):
        grid   ([[cell]]) : world grid
        row    (int)      : agent row
        col    (int)      : agent column
        wumpus_alive (bool)

    Response (JSON):
        stench  (bool)
        breeze  (bool)
        glitter (bool)
        adjacent ([[r,c]]) : adjacent cell coordinates
    """
    data = request.get_json(force=True) or {}
    grid = data.get("grid", [])
    row = int(data.get("row", 0))
    col = int(data.get("col", 0))
    wumpus_alive = bool(data.get("wumpus_alive", True))

    if not grid:
        return jsonify({"error": "Missing grid"}), 400

    rows = len(grid)
    cols = len(grid[0]) if rows > 0 else 0

    adjacent = []
    if row > 0:       adjacent.append([row - 1, col])
    if row < rows - 1: adjacent.append([row + 1, col])
    if col > 0:        adjacent.append([row, col - 1])
    if col < cols - 1: adjacent.append([row, col + 1])

    stench = any(grid[r][c].get("wumpus") and wumpus_alive for r, c in adjacent)
    breeze = any(grid[r][c].get("pit") for r, c in adjacent)
    glitter = bool(grid[row][col].get("gold"))

    return jsonify({
        "stench": stench,
        "breeze": breeze,
        "glitter": glitter,
        "adjacent": adjacent
    })


# ─── Health Check ─────────────────────────────────────────────────────────────

@app.route("/api/health", methods=["GET"])
def health():
    """Server health check endpoint."""
    return jsonify({
        "status": "ok",
        "server": "Wumpus World KB Agent",
        "version": "1.0.0"
    })


# ─── CNF Conversion Utility ──────────────────────────────────────────────────

@app.route("/api/cnf", methods=["POST"])
def to_cnf():
    """
    Convert a simple propositional biconditional to CNF clauses.

    Supports: B_{r,c} ↔ (P_r1_c1 ∨ P_r2_c2 ∨ ...)
    Which converts to:
      (~B ∨ P1 ∨ P2 ...) ∧ (~P1 ∨ B) ∧ (~P2 ∨ B) ...

    Request body (JSON):
        head   (str)   : e.g. "B_1_1"
        body   ([str]) : e.g. ["P_0_1", "P_1_0", "P_2_1", "P_1_2"]
        value  (bool)  : whether head is true or false

    Response (JSON):
        clauses ([[str]]) : CNF clause list
    """
    data = request.get_json(force=True) or {}
    head = data.get("head", "")
    body = data.get("body", [])
    head_value = bool(data.get("value", True))

    if not head or not body:
        return jsonify({"error": "Missing head or body"}), 400

    clauses = []
    neg_head = negate_literal(head)

    if head_value:
        # head is TRUE: ~head ∨ body[0] ∨ body[1] ...  (head → disjunction)
        clauses.append([neg_head] + list(body))
        # For each body literal: ~body_i ∨ head  (each body_i → head)
        for lit in body:
            clauses.append([negate_literal(lit), head])
    else:
        # head is FALSE: ~P_i for each neighbor (no pit/wumpus nearby)
        for lit in body:
            clauses.append([negate_literal(lit)])

    return jsonify({"clauses": clauses})


# ─── Entry Point ─────────────────────────────────────────────────────────────

if __name__ == "__main__":
    port = int(os.environ.get("PORT", 5000))
    debug = os.environ.get("FLASK_DEBUG", "true").lower() == "true"
    print(f"""
╔═══════════════════════════════════════════════╗
║   Wumpus World Knowledge-Based Agent Server   ║
║   http://localhost:{port:<5}                       ║
║   API Endpoints:                              ║
║     POST /api/generate-world                  ║
║     POST /api/resolution                      ║
║     POST /api/percepts                        ║
║     POST /api/cnf                             ║
║     GET  /api/health                          ║
╚═══════════════════════════════════════════════╝
    """)
    app.run(host="0.0.0.0", port=port, debug=debug)