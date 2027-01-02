# The Burns–Katok (1985) Conjecture Holds for All but Countably Many Metrics in Explicit Families

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/MVFFW.BNQDQ  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25814543  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25811092

## Abstract

Burns and Katok conjectured in 1985 that a closed negatively curved manifold is determined up to isometry by the lengths of its closed geodesics, marked by their free homotopy classes. The conjecture is open in dimension n ≥ 4, where we prove three kinds of partial results. First, a metric known on one side of a hypersurface is determined near a point of it, up to an isometry that fixes the known side, by the distances between nearby points there, if the second fundamental form on the unknown side is positive definite on a tangent two-plane. So the distances on an open subset with complement small at infinity determine a complete simply connected manifold of pinched negative curvature among all complete ones of the same dimension. Second, through every negatively curved metric we construct explicit families with any finite number of parameters in which all but at most countably many metrics are determined by their marked lengths. They can preserve the scalar curvature and all marked lengths up to a given bound. Third, consider a length-preserving marking between two real analytic metrics that is not induced by an isometry. A space of divergence-free variations of one metric, all of frequency at most R and all matched up to a fixed factor by variations of the other, has dimension at most CR^(n−ε). The transfer of variations from one metric to the other is compact exactly when no nonempty compact system of tangent lines is closed under the crossings of Jacobi fields. For fixed manifolds and marking, the logarithms of the length functions of all real analytic pairs with compact transfer, scaled so that one length is one, lie in countably many Lipschitz images of finite dimensional sets. In stability estimates near such a pair, allowing finitely many further lengths, the supremum of the admissible powers of the length discrepancy is zero, one or a rational number at most 1/2.

## Contents

- `paper/marked_length_local_recovery_v2.pdf`: the paper (v2, 141 pages).
- `paper/marked_length_local_recovery_v2.tex`: its LaTeX source.
- `lean/`: Lean 4 formalization files (see `lean/README.md`).
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_marked_length_local_recovery/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_marked_length_local_recovery/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 23:05:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982374** (`2026-12-30 23:17:40 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_marked_length_local_recovery/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_marked_length_local_recovery/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 23:45:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982378** (`2026-12-30 23:51:40 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
