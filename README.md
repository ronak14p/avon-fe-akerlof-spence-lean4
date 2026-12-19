# How far does a market unravel?

[Paper](main.pdf) · [Proof statements](statements.txt) · [Assumption record](assumptions.tsv) · [Axiom dependencies](axioms.txt) · [Exact replay](verification.txt)

## Results

- [Finite adverse selection](Papers/Akerlof1970/Cascade.lean) proves the greatest trading fixed point and the complete collapse, partial and full trade tests for ordered classes with positive real weights. A longest path gives exact repricing time. The depth and strict loss bounds have explicit sharpness constructions.
- [Competitive signaling](Papers/Spence1973/Signaling.lean) characterizes pure pooling and separation with two types and linear costs. After deletion of equilibrium-dominated types, a competitive response deters both types exactly under the reduced test. A common payoff margin selects the Riley outcome and measures extra spending among separators. An interior pooling signal matches Riley welfare.

These are adaptations. The goods market uses simultaneous repricing from full trade and allows negative gains on some units. The labor market uses weak incentives, continuous education and fixed productivity. The refinement selects the outcome, leaving room for different unused-signal wages. See [scope comparison](OVERLAP.md).

## Reproduce

Use Lean and Mathlib 4.33.1, Bash, Python 3.10 or newer, Poppler, GNU coreutils and Tectonic 0.17.0 with its cached bundle. The checked run used Python 3.14.8. A fresh Lake installation can fetch dependencies and the matching Mathlib cache with `lake exe cache get`. For an offline run, provision those packages and the TeX bundle first. The build searches the pinned toolchain directory and then PATH.

    sha256sum --check SHA256SUMS.txt
    ./build.sh

For numerical replay alone run `python3 verify.py`. It uses the standard library and regenerates the two TikZ figures. The full build regenerates the appendix, Markdown records, Lean audit commands, theorem reports, figures, numerical receipt and PDF. It checks statement and axiom coverage, page count, file membership and byte identity against the supplied manifest. The manifest excludes itself and the Lake cache. The epoch is fixed for reproducible PDF metadata.

## Assumptions and integration

[The ledger](assumptions.tsv) contains one row per declaration with the basis, source, conditions, role and whitespace-normalized local Lean text. The theorem statements in [statements.txt](statements.txt) include implicit section variables. [The appendix source](tables.tex) and the [Akerlof](ledger/paper-reference/Akerlof1970.md) and [Spence](ledger/paper-reference/Spence1973.md) indexes are generated from the ledger. Source page references identify the motivation for each adaptation. Additional model conventions and deductions are labeled separately.

The two module folders use the [Formal Economics paper layout](https://github.com/formal-economics/formal-economics/blob/main/papers/README.md). For integration, place them under the upstream Papers source directory and add the two imports from [Papers.lean](Papers.lean) to its existing root. Keep the upstream root and dependency pins. The public project inspected uses Lean 4.31.0. Compatibility with that toolchain, review under its source-faithfulness process and upstream status entries remain separate integration work. This standalone package makes no claim of upstream acceptance.
