"""Audit the tracked files and the statement/proof boundary."""
import json
import re
import subprocess
from pathlib import Path

import yaml


def require(ok, label):
    if not ok:
        raise SystemExit("FAIL " + label)
    print("PASS " + label)


doc = Path("formalization.yaml")
if doc.is_symlink() or not doc.is_file():
    raise SystemExit("Expected a regular metadata file")
metadata = yaml.safe_load(doc.read_text(encoding="utf-8"))
project = metadata["project"]
readme = Path("README.md").read_text(encoding="utf-8")
license_text = Path("LICENSE").read_text(encoding="utf-8")
name = ["Hirofumi Nakano"]
forbidden = "\u306a\u304b\u306e"
require(metadata["version"] == "v0.4", "version == v0.4")
require(project["authors"] == name, f"authors == {name}")
require(project["responsible_maintainers"] == name, f"responsible_maintainers == {name}")
require(forbidden not in readme, "README disallowed name count == 0")
require("Copyright 2026 Hirofumi Nakano" in license_text and "[yyyy]" not in license_text,
        "LICENSE Copyright 2026 Hirofumi Nakano and placeholder count == 0")

repo = "https://github.com/nakanoh/buchi5-omega6-bound"
rev = "d3dbc6f0a6e87ee69238d653b045db30ca5a6c63"
source = "FormalConjectures/Wikipedia/Buchi.lean"
require(project["repository"] == metadata["repository"]["url"] == repo and any(
    rev in s.get("location", "") and source in s.get("location", "")
    for s in metadata["sources"]), "repository and pinned upstream source")
cfg = json.loads(Path("comparator.json").read_text())
require(cfg == {
    "challenge_module": "Challenge", "solution_module": "Solution",
    "theorem_names": ["Buchi5.omega6_bound"],
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
}, "comparator configuration")

files = [Path(s) for s in subprocess.check_output(
    ["git", "ls-files", "-z"], text=True).split("\0") if s]
sources = [p for p in files if p.suffix == ".lean"]
challenge = Path("Challenge.lean")
require(challenge in sources and Path("Solution.lean") in sources, "both entry points")
require(all(not p.is_symlink() and p.read_text().splitlines()[0] == "module"
            and len(p.read_text().splitlines()) <= (1000 if p == challenge else 10000)
            for p in sources) and challenge.stat().st_size <= 100 * 1024,
        f"module headers, regular files, size limits ({len(sources)} files)")
prohibited = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b")
bad = [(str(p), m.group()) for p in sources if p != challenge
       for m in prohibited.finditer(p.read_text())]
require(not bad, f"proof forbidden tokens = {len(bad)} {bad}")
require(all(not re.search(r"(?m)^\s*(?:public\s+)?import\s+Challenge\b", p.read_text())
            for p in sources if p != challenge), "proof independent of Challenge")

paths = r"/(?:working_dir|workspace|mnt/data|home|Users|tmp|private/tmp|root|opt)/|[A-Za-z]:\\"
secrets = (r"(?:gh[pousr]_|github_pat_)[a-zA-Z0-9_]{20,}|AKIA[A-Z0-9]{16}|"
           r"-----BEGIN [A-Z ]*PRIVATE KEY-----|https?://[^/\s]+@|"
           r"(?:token|password|secret|api_key)\s*[=:]\s*['\"]?[a-zA-Z0-9_+-]{12,}")
local = re.compile(paths + "|" + secrets, re.I)
public = {"github.com", "www.apache.org", "apache.org"}
urls = re.compile(r"https?://([A-Za-z0-9_.-]+)", re.I)
hits = [str(p) for p in files if local.search(p.read_text()) or
        any(host not in public for host in urls.findall(p.read_text()))]
require(not hits, f"local path / non-public URL / secret matches = {len(hits)} {hits}")
