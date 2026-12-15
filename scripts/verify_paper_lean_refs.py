#!/usr/bin/env python3
r"""Zero-Lean-dependency static cross-reference and hygiene verifier for cycle-quantum-walk-uniform-mixing.

Checks:
1. Audit.lean contains exactly 9 unique `#print axioms CycleUniformMixing.Challenge.<name>` entries
   and the `rfl` definitional equality check for `CycleUniformMixing.Challenge.SchanuelConjecture`.
2. comparator.json contains the exact same 9 unique `CycleUniformMixing.Challenge.<name>` entries
   (with challenge_module = Challenge, solution_module = Solution, enable_nanoda = true, and
   permitted_axioms subset of {propext, Quot.sound, Classical.choice}).
3. Challenge.lean and Solution.lean both declare all 9 theorems and share verbatim identical
   `public import` headers and 5 public definitions (`cycleAdj`, `cycleWalk`, `HasUniformMixing`,
   `SchanuelConjecture`, `cycleEig`).
4. Pure-kernel hygiene: zero `sorry`, `admit`, `native_decide`, custom `axiom`, `unsafe`,
   `implemented_by`, or `@[extern` in all 11 proof/audit Lean files (and zero of those except
   `sorry` in Challenge.lean).
5. Metadata & syntax validity: formalization.yaml (v0.4, 9/9 aligned, balanced parentheses/brackets,
   consistent `review` block with no bogus reviewer placeholders), CITATION.cff (1.2.0, required
   fields, title match), .zenodo.json (MIT, software, creators/ORCID, keywords, title match), and
   zero fabricated/placeholder Zenodo DOIs.
6. Zero dead references to gitignored `refs/` and zero forbidden overclaiming/hype phrases across
   all tracked public/documentation files.
7. Cross-references: all 9/9 exported `CycleUniformMixing.Challenge.<name>` theorems are cited in
   paper/main.tex, README.md, and formalization.yaml; every `\leanid{...}`, `\leanmod{...}`, and
   qualified `CycleUniformMixing.*` reference in paper/**/*.tex resolves to a real declaration or
   file in this repository; and all LaTeX `\ref`/`\eqref` and `\cite`/`\bibitem` keys match cleanly.
8. Live line-count synchronization: actual per-file, core (8 modules), and total (12 Lean files)
   line counts match the figures reported in README.md, formalization.yaml, .zenodo.json, and
   paper/main.tex.
"""
from __future__ import annotations

import json
import pathlib
import re
import sys

import yaml

REPO = pathlib.Path(__file__).resolve().parent.parent
AUDIT = REPO / "Audit.lean"
CHALLENGE = REPO / "Challenge.lean"
SOLUTION = REPO / "Solution.lean"
COMPARATOR = REPO / "comparator.json"
FORMALIZATION = REPO / "formalization.yaml"
ZENODO = REPO / ".zenodo.json"
CITATION = REPO / "CITATION.cff"
README = REPO / "README.md"
LICENSE_FILE = REPO / "LICENSE"
CORE_FILES = sorted((REPO / "CycleUniformMixing").glob("*.lean"))
PROOF_FILES = CORE_FILES + [REPO / "CycleUniformMixing.lean", AUDIT, SOLUTION]
ALL_LEAN_FILES = PROOF_FILES + [CHALLENGE]
TEX_FILES = sorted((REPO / "paper").rglob("*.tex"))

VALID_NAMESPACES = {
    "CycleUniformMixing",
    "CycleUniformMixing.Challenge",
    "CycleUniformMixing.*",
    "CycleUniformMixing.Challenge.*",
}


def strip_lean_comments(src: str) -> str:
    """Strip Lean line comments (`-- ...`) and nested block comments (`/- ... -/`)."""
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            j = src.find("\n", i)
            i = n if j == -1 else j
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            i += 1
    return "".join(out)


def collect_lean_decls(path: pathlib.Path) -> set[str]:
    """Collect declared theorem/lemma/def/abbrev/structure/inductive/class names."""
    code = strip_lean_comments(path.read_text(encoding="utf-8"))
    decls: set[str] = set()
    decl_re = re.compile(
        r"^\s*(?:(?:private|protected|public|noncomputable)\s+)*"
        r"(?:theorem|lemma|def|abbrev|structure|inductive|class)\s+([A-Za-z_][A-Za-z0-9_'\.]*)",
        re.MULTILINE,
    )
    ns_stack: list[str] = []
    for line in code.splitlines():
        m_ns = re.match(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_\.]*)", line)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            continue
        m_end = re.match(r"^\s*end\s+([A-Za-z_][A-Za-z0-9_\.]*)", line)
        if m_end and ns_stack:
            ns_stack.pop()
            continue
        m_d = decl_re.match(line)
        if m_d:
            name = m_d.group(1)
            decls.add(name)
            if "." in name:
                decls.add(name.split(".")[-1])
            for ns in ns_stack:
                decls.add(f"{ns}.{name}")
                if "." in ns:
                    decls.add(f"{ns.split('.')[-1]}.{name}")
    return decls


def check_balanced_delimiters(text: str, label: str, errors: list[str]) -> None:
    """Check balanced parentheses `()` and square brackets `[]` in prose metadata."""
    # Allow intentional interval notation like `[0, N)` only if absent; in YAML prose we expect strict balance.
    pairs = {"(": ")", "[": "]"}
    closing = {")": "(", "]": "["}
    stack: list[str] = []
    for ch in text:
        if ch in pairs:
            stack.append(ch)
        elif ch in closing:
            if not stack or stack[-1] != closing[ch]:
                errors.append(f"Unbalanced delimiter '{ch}' in {label}")
                return
            stack.pop()
    if stack:
        errors.append(f"Unclosed delimiter(s) {stack} in {label}")


def walk_yaml_strings(obj: object, path: str, errors: list[str]) -> None:
    if isinstance(obj, str):
        check_balanced_delimiters(obj, path, errors)
    elif isinstance(obj, list):
        for idx, item in enumerate(obj):
            walk_yaml_strings(item, f"{path}[{idx}]", errors)
    elif isinstance(obj, dict):
        for k, v in obj.items():
            walk_yaml_strings(v, f"{path}.{k}", errors)


def main() -> int:
    errors: list[str] = []

    for req_file in [AUDIT, CHALLENGE, SOLUTION, COMPARATOR, FORMALIZATION, ZENODO, CITATION, README, LICENSE_FILE]:
        if not req_file.is_file():
            errors.append(f"Missing required repository file: {req_file.relative_to(REPO)}")
    if errors:
        print("VERIFICATION FAILED:")
        for e in errors:
            print("  -", e)
        return 1

    # 1. Audit.lean: exactly 9 unique `#print axioms` entries + rfl Schanuel check
    audit_text = AUDIT.read_text(encoding="utf-8")
    audited = re.findall(r"#print\s+axioms\s+(CycleUniformMixing\.Challenge\.[A-Za-z0-9_'\.]+)", audit_text)
    if len(audited) != 9:
        errors.append(f"Expected 9 audited theorems in Audit.lean, found {len(audited)}")
    if len(set(audited)) != len(audited):
        errors.append("Duplicate #print axioms entries in Audit.lean")
    if "CycleUniformMixing.Challenge.SchanuelConjecture" not in audit_text or "rfl" not in audit_text:
        errors.append("Audit.lean is missing the definitional rfl check for SchanuelConjecture")

    # 2. comparator.json: exactly 9 unique entries matching Audit.lean
    comp_data = json.loads(COMPARATOR.read_text(encoding="utf-8"))
    if comp_data.get("challenge_module") != "Challenge":
        errors.append(f"Unexpected challenge_module: {comp_data.get('challenge_module')}")
    if comp_data.get("solution_module") != "Solution":
        errors.append(f"Unexpected solution_module: {comp_data.get('solution_module')}")
    if comp_data.get("enable_nanoda") is not True:
        errors.append("comparator.json must have enable_nanoda = true")
    permitted = set(comp_data.get("permitted_axioms", []))
    if not permitted.issubset({"propext", "Quot.sound", "Classical.choice"}):
        errors.append(f"Non-standard permitted_axioms in comparator.json: {permitted}")
    compared = comp_data.get("theorem_names", [])
    if len(compared) != 9:
        errors.append(f"Expected 9 compared theorems in comparator.json, found {len(compared)}")
    if len(set(compared)) != len(compared):
        errors.append("Duplicate entries in comparator.json theorem_names")
    if set(compared) != set(audited):
        errors.append(
            f"Audit.lean vs comparator.json mismatch: audit-only={set(audited) - set(compared)}, "
            f"comp-only={set(compared) - set(audited)}"
        )

    # 3. Collect declarations & verify Challenge/Solution alignment
    core_decls: set[str] = set()
    for p in CORE_FILES:
        core_decls |= collect_lean_decls(p)
    challenge_decls = collect_lean_decls(CHALLENGE)
    solution_decls = collect_lean_decls(SOLUTION)
    all_decls = core_decls | challenge_decls | solution_decls

    for fq in compared:
        short = fq.removeprefix("CycleUniformMixing.Challenge.")
        if short not in challenge_decls:
            errors.append(f"Compared theorem missing from Challenge.lean: {fq}")
        if short not in solution_decls:
            errors.append(f"Compared theorem missing from Solution.lean: {fq}")
        if short not in core_decls:
            errors.append(f"Compared theorem missing from CycleUniformMixing/*.lean: {short}")

    for pub_def in ("cycleAdj", "cycleWalk", "HasUniformMixing", "SchanuelConjecture", "cycleEig"):
        if pub_def not in challenge_decls or pub_def not in solution_decls:
            errors.append(f"Public definition `{pub_def}` missing from Challenge.lean or Solution.lean")

    # 3b. Verbatim alignment of `public import` headers and the 5 public `def` blocks
    ch_text = CHALLENGE.read_text(encoding="utf-8")
    sol_text = SOLUTION.read_text(encoding="utf-8")
    ch_pub_imports = [ln.strip() for ln in ch_text.splitlines() if ln.strip().startswith("public import ")]
    sol_pub_imports = [ln.strip() for ln in sol_text.splitlines() if ln.strip().startswith("public import ")]
    if ch_pub_imports != sol_pub_imports:
        errors.append("Challenge.lean and Solution.lean `public import` headers differ")

    def extract_public_defs_block(src: str) -> str:
        m = re.search(
            r"(namespace CycleUniformMixing\.Challenge\b.*?)(?=\ntheorem hasUniformMixing_three\b)",
            src,
            re.DOTALL,
        )
        return m.group(1).strip() if m else ""

    ch_defs_block = extract_public_defs_block(ch_text)
    sol_defs_block = extract_public_defs_block(sol_text)
    if not ch_defs_block or ch_defs_block != sol_defs_block:
        errors.append("Challenge.lean and Solution.lean public definition blocks are not verbatim identical")

    # 4. Pure-kernel hygiene and native `module` header check across all 12 Lean files
    for p in ALL_LEAN_FILES:
        first_line = p.read_text(encoding="utf-8").splitlines()[0].strip() if p.read_text(encoding="utf-8").splitlines() else ""
        if first_line != "module":
            errors.append(f"{p.relative_to(REPO)} must begin with the `module` header keyword (found {first_line!r})")
    forbid_proof = [
        (r"\bsorry\b", "sorry"),
        (r"\badmit\b", "admit"),
        (r"\bnative_decide\b", "native_decide"),
        (r"(?m)^\s*axiom\b", "custom axiom"),
        (r"\bunsafe\b", "unsafe"),
        (r"\bimplemented_by\b", "implemented_by"),
        (r"@\[extern\b", "@[extern]"),
    ]
    forbid_challenge = [item for item in forbid_proof if item[1] != "sorry"]

    for p in PROOF_FILES:
        code = strip_lean_comments(p.read_text(encoding="utf-8"))
        for pat, label in forbid_proof:
            if re.search(pat, code):
                errors.append(f"Forbidden {label} in {p.relative_to(REPO)}")

    ch_code = strip_lean_comments(CHALLENGE.read_text(encoding="utf-8"))
    for pat, label in forbid_challenge:
        if re.search(pat, ch_code):
            errors.append(f"Forbidden {label} in Challenge.lean")

    # 5. Validate formalization.yaml, CITATION.cff, .zenodo.json
    fy = yaml.safe_load(FORMALIZATION.read_text(encoding="utf-8"))
    if fy.get("version") != "v0.4":
        errors.append(f"Expected formalization.yaml version v0.4, got {fy.get('version')}")
    if fy.get("status", {}).get("sorry_count") != 0:
        errors.append("formalization.yaml status.sorry_count must be 0")
    if fy.get("status", {}).get("sorry_in_definitions") != 0:
        errors.append("formalization.yaml status.sorry_in_definitions must be 0")
    if fy.get("status", {}).get("axioms") != []:
        errors.append("formalization.yaml status.axioms must be []")
    if fy.get("alignment", {}).get("namespace") != "CycleUniformMixing.Challenge":
        errors.append("formalization.yaml alignment.namespace must be CycleUniformMixing.Challenge")
    aligned_leaks = [s["lean"] for s in fy.get("alignment", {}).get("statements", [])]
    if len(aligned_leaks) != 9 or set(aligned_leaks) != set(compared):
        errors.append(
            f"formalization.yaml alignment mismatch: missing={set(compared) - set(aligned_leaks)}, "
            f"extra={set(aligned_leaks) - set(compared)}"
        )
    walk_yaml_strings(fy, "formalization.yaml", errors)

    review_block = fy.get("review", {})
    valid_review_statuses = {"unchecked", "self-assessed", "agent-reviewed", "human-reviewed", "peer-reviewed"}
    if review_block.get("status") not in valid_review_statuses:
        errors.append(f"Unexpected formalization.yaml review.status: {review_block.get('status')}")
    reviewers = review_block.get("reviewers", [])
    if not isinstance(reviewers, list):
        errors.append("formalization.yaml review.reviewers must be a list")
    else:
        for r in reviewers:
            if not isinstance(r, str) or r.strip().lower() in {"", "none", "n/a", "tbd", "pending"}:
                errors.append(f"Bogus sentinel entry in formalization.yaml review.reviewers: {r!r}")
    if not isinstance(review_block.get("notes"), str) or not review_block["notes"].strip():
        errors.append("formalization.yaml review.notes must be a non-empty string")

    proj_title = fy.get("project", {}).get("name", "")
    cff = yaml.safe_load(CITATION.read_text(encoding="utf-8"))
    if cff.get("cff-version") != "1.2.0":
        errors.append(f"Unexpected CITATION.cff cff-version: {cff.get('cff-version')}")
    expected_concept_doi = "10.5281/zenodo.25246709"
    allowed_zenodo_dois = {"10.5281/zenodo.25246709", "10.5281/zenodo.25246710"}
    if cff.get("doi") != expected_concept_doi:
        errors.append(f"CITATION.cff doi mismatch: expected {expected_concept_doi}, got {cff.get('doi')}")
    if cff.get("title") != proj_title:
        errors.append("CITATION.cff title does not match formalization.yaml project.name")
    if cff.get("license") != "MIT":
        errors.append(f"Unexpected CITATION.cff license: {cff.get('license')}")
    if not cff.get("repository-code") or not cff.get("version"):
        errors.append("CITATION.cff must define non-empty repository-code and version")
    cff_authors = cff.get("authors", [])
    if not cff_authors or not all(
        a.get("family-names") and a.get("given-names") and a.get("orcid") for a in cff_authors
    ):
        errors.append("CITATION.cff authors must include family-names, given-names, and orcid")

    zj = json.loads(ZENODO.read_text(encoding="utf-8"))
    if zj.get("license") != "MIT":
        errors.append(f"Unexpected .zenodo.json license: {zj.get('license')}")
    if zj.get("upload_type") != "software":
        errors.append(f"Unexpected .zenodo.json upload_type: {zj.get('upload_type')}")
    if zj.get("title") != proj_title:
        errors.append(".zenodo.json title does not match formalization.yaml project.name")
    zj_creators = zj.get("creators", [])
    if not zj_creators or not all(c.get("name") and c.get("orcid") for c in zj_creators):
        errors.append(".zenodo.json creators must be non-empty with name and orcid")
    if not isinstance(zj.get("description"), str) or len(zj["description"].strip()) < 100:
        errors.append(".zenodo.json description is missing or too short")
    if not isinstance(zj.get("keywords"), list) or len(zj["keywords"]) < 3:
        errors.append(".zenodo.json keywords must be a non-empty list (>= 3 keywords)")

    # 6. Zero dead `refs/` links, zero fabricated Zenodo DOIs, and forbidden hype/error phrase guard
    public_files = [README, FORMALIZATION, ZENODO, CITATION] + TEX_FILES
    if (REPO / "docs" / "proof_blueprint.md").is_file():
        public_files.append(REPO / "docs" / "proof_blueprint.md")
    forbidden_prose = [
        (r"\bfirst in history\b", "unsupported priority claim 'first in history'"),
        (r"\bfirst Lean formalization\b", "unsupported priority claim 'first Lean formalization'"),
        (r"\bfirst ever\b", "unsupported priority claim 'first ever'"),
        (r"\bevery declaration in the library\b", "overclaiming Audit.lean scope"),
        (r"\bproves Schanuel'?s conjecture unconditionally\b", "false unconditional Schanuel claim"),
        (r"\bRule 9b\b", "internal workflow jargon 'Rule 9b'"),
        (r"\b611[-–—]+620\b", "wrong Ahmadi2003 page range 611-620 (should be 611-618)"),
        (r"\bgraph admitting (?:instantaneous )?uniform mixing has eigenvalues that are roots of unity\b",
         "incorrect statement of Mullin's question (must refer to eigenvalues of U(tau), not the graph)"),
    ]
    for pf in public_files:
        text = pf.read_text(encoding="utf-8")
        if re.search(r"(?<![A-Za-z0-9_])refs/", text):
            errors.append(f"Gitignored `refs/` path reference found in {pf.relative_to(REPO)}")
        for m in re.finditer(r"10\.5281/zenodo\.[A-Za-z0-9]+", text):
            if m.group(0) not in allowed_zenodo_dois:
                errors.append(f"Unverified/placeholder Zenodo DOI {m.group(0)} found in {pf.relative_to(REPO)}")
        for pat, desc in forbidden_prose:
            if re.search(pat, text, re.IGNORECASE):
                errors.append(f"Forbidden phrase ({desc}) found in {pf.relative_to(REPO)}")
    for pf in [README, FORMALIZATION, CITATION, REPO / "paper" / "main.tex"]:
        if expected_concept_doi not in pf.read_text(encoding="utf-8"):
            errors.append(f"Missing minted Concept DOI {expected_concept_doi} in {pf.relative_to(REPO)}")

    # 7. Cross-reference checks in README.md and paper/**/*.tex
    readme_text = README.read_text(encoding="utf-8")
    for fq in compared:
        if fq not in readme_text:
            errors.append(f"Exported theorem missing from README.md: {fq}")

    if not TEX_FILES:
        errors.append("No .tex files found under paper/")
    else:
        combined_raw = "\n".join(p.read_text(encoding="utf-8") for p in TEX_FILES)
        combined_norm = (
            combined_raw.replace("\\allowbreak ", "")
            .replace("\\allowbreak", "")
            .replace("\\_", "_")
        )

        # 7a. All 9/9 comparator theorems cited with full CycleUniformMixing.Challenge.<name>
        for fq in compared:
            if not re.search(rf"(?<![A-Za-z0-9_]){re.escape(fq)}(?![A-Za-z0-9_])", combined_norm):
                errors.append(f"Comparator theorem not cited with full name in paper/: {fq}")

        # 7b. Every \leanid{...} resolves to a real Lean declaration or valid namespace
        for tf in TEX_FILES:
            raw = tf.read_text(encoding="utf-8")
            for m in re.finditer(r"\\leanid\{([^}]+)\}", raw):
                ident = m.group(1).strip().replace("\\_", "_")
                if ident in VALID_NAMESPACES:
                    continue
                stripped = ident
                for prefix in ("CycleUniformMixing.Challenge.", "CycleUniformMixing."):
                    if stripped.startswith(prefix):
                        stripped = stripped[len(prefix) :]
                if stripped not in all_decls and ident not in all_decls:
                    errors.append(f"Unresolved \\leanid{{{ident}}} in {tf.relative_to(REPO)}")

            # 7c. Every \leanmod{...} resolves to an existing file or directory
            for m in re.finditer(r"\\leanmod\{([^}]+)\}", raw):
                mod_path = m.group(1).strip().replace("\\_", "_")
                cand1 = REPO / mod_path
                cand2 = REPO / "CycleUniformMixing" / mod_path
                if not (cand1.exists() or cand2.exists()):
                    errors.append(f"Unresolved \\leanmod{{{mod_path}}} in {tf.relative_to(REPO)}")

            # 7d. Check qualified CycleUniformMixing.<ident> mentions
            module_names = {p.stem for p in CORE_FILES} | {"Challenge", "Solution", "Audit", "lean"}
            norm = raw.replace("\\_", "_")
            for m in re.finditer(r"\bCycleUniformMixing\.(Challenge\.)?([A-Za-z_][A-Za-z0-9_\.]*)", norm):
                is_ch = bool(m.group(1))
                tail = m.group(2).rstrip(".")
                if not tail or tail in module_names or tail in VALID_NAMESPACES:
                    continue
                if is_ch:
                    if tail not in challenge_decls:
                        errors.append(
                            f"Unresolved qualified reference CycleUniformMixing.Challenge.{tail} "
                            f"in {tf.relative_to(REPO)}"
                        )
                else:
                    if tail not in all_decls and tail.split(".")[0] not in module_names:
                        errors.append(
                            f"Unresolved qualified reference CycleUniformMixing.{tail} "
                            f"in {tf.relative_to(REPO)}"
                        )

        # 7e. LaTeX \ref/\eqref and \cite/\bibitem integrity across paper/**/*.tex
        tex_labels = set(re.findall(r"\\label\{([^}]+)\}", combined_raw))
        tex_refs = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", combined_raw))
        missing_labels = sorted(tex_refs - tex_labels)
        if missing_labels:
            errors.append(f"Undefined LaTeX \\ref/\\eqref target(s) in paper/: {missing_labels}")

        tex_bibitems = set(re.findall(r"\\bibitem\{([^}]+)\}", combined_raw))
        tex_cites: set[str] = set()
        for m in re.finditer(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", combined_raw):
            for key in m.group(1).split(","):
                if key.strip():
                    tex_cites.add(key.strip())
        missing_bibs = sorted(tex_cites - tex_bibitems)
        uncited_bibs = sorted(tex_bibitems - tex_cites)
        if missing_bibs:
            errors.append(f"Undefined LaTeX \\cite key(s) in paper/: {missing_bibs}")
        if uncited_bibs:
            errors.append(f"Uncited \\bibitem key(s) in paper/: {uncited_bibs}")

    # 8. Live line-count consistency (subtotals, totals, and per-file inventory tables)
    file_line_counts = {p: len(p.read_text(encoding="utf-8").splitlines()) for p in ALL_LEAN_FILES}
    core_lines = sum(file_line_counts[p] for p in CORE_FILES)
    total_lines = sum(file_line_counts.values())
    core_str = f"{core_lines:,}"
    total_str = f"{total_lines:,}"
    for pf in [README, FORMALIZATION, ZENODO]:
        text = pf.read_text(encoding="utf-8")
        if core_str not in text or total_str not in text:
            errors.append(
                f"Line-count mismatch in {pf.relative_to(REPO)} (expected core={core_str}, total={total_str})"
            )
    if TEX_FILES:
        tex_raw = "\n".join(p.read_text(encoding="utf-8") for p in TEX_FILES)
        core_tex = f"{core_lines:,}".replace(",", "{,}")
        total_tex = f"{total_lines:,}".replace(",", "{,}")
        if core_tex not in tex_raw or total_tex not in tex_raw:
            errors.append(
                f"Line-count mismatch in paper/*.tex (expected core={core_tex}, total={total_tex})"
            )
        for lp, nlines in file_line_counts.items():
            rel = str(lp.relative_to(REPO))
            n_md = f"{nlines:,}"
            n_tex = n_md.replace(",", "{,}")
            if not re.search(rf"{re.escape(rel)}.*?\|\s*{re.escape(n_md)}\s*\|", readme_text):
                errors.append(f"Per-file line count mismatch in README.md for {rel} (expected {n_md})")
            if not re.search(rf"\\leanmod\{{{re.escape(rel)}\}}\s*&\s*{re.escape(n_tex)}\s*&", tex_raw):
                errors.append(f"Per-file line count mismatch in paper/*.tex for {rel} (expected {n_tex})")

    if errors:
        print("VERIFICATION FAILED:")
        for e in errors:
            print("  -", e)
        return 1

    print(f"OK: {len(audited)}/9 Audit.lean theorems and SchanuelConjecture rfl unfolded-type check verified.")
    print(f"OK: {len(compared)}/9 comparator.json theorems and verbatim Challenge/Solution public interface verified across core modules, formalization.yaml, README.md, and paper/main.tex.")
    print(f"OK: Pure-kernel hygiene and per-file line counts passed across {len(ALL_LEAN_FILES)} Lean files ({core_str} core lines / {total_str} total lines; 0 sorry/admit/native_decide/custom axiom in proof files).")
    print("OK: formalization.yaml (v0.4, balanced delimiters, clean review block), CITATION.cff, and .zenodo.json validated with zero placeholder DOIs.")
    print("OK: Zero gitignored refs/ links, zero forbidden prose phrases; all \\leanid, \\leanmod, qualified CycleUniformMixing.*, LaTeX \\ref/\\label, and \\cite/\\bibitem references resolved.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
