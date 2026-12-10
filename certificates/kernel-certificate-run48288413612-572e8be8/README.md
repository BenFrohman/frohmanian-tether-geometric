# Official CI kernel certificate: run 48288413612 on commit 572e8be8

`kernel-certificate-run48288413612.zip` is the GitHub Actions artifact `kernel-certificate`
(artifact id 16276271811) from the push run of the workflow "Kernel certificate":

- Run: https://github.com/BenFrohman/frohmanian-tether-geometric/actions/runs/48288413612 (conclusion: success)
- Commit: 572e8be841dfb54a0ff6ac2f381cabe879cc4fb7 (gateaux-pairing, "Merge pull request #8 from BenFrohman/fix/lean-version-statements-20261209")
- Run date: 2026-12-09 05:08 CT (11:08 UTC)
- Artifact expires on GitHub: 2027-03-09
- Zip SHA-256: c7dd847c753d043a0b22db1982f21e52a2e2d9f9fe9f47d6294fd1be35eb6606

The zip is committed byte-for-byte as GitHub produced it (downloaded from the artifact API; its
members were checked against `gh run download` of the same artifact). The Lean sources, lakefile,
lake-manifest.json and lean-toolchain at 572e8be8 are identical to those on `gateaux-pairing` when this file was added.

Contents (15 files, unmodified; SHA-256 of each in `SHA256SUMS.txt`):
KernelCertificateAudit.lean, axioms.raw.txt, axioms.txt, build.log, environment.txt, lake-manifest.json, lake-manifest.json.sha256, lake-manifest.json.sha256sum, lean-toolchain, lean-toolchain.sha256, lean-toolchain.sha256sum, leanchecker.txt, modules.txt, sorry-scan.txt, versions.txt.

Result lines, quoted from the files:
- environment.txt: `lean-toolchain: leanprover/lean4:v4.30.0-rc1`
- build.log: `Build completed successfully (2714 jobs).`
- sorry-scan.txt: `RESULT: 0 hits`
- axioms.txt: `AUDIT PASS: 529 theorems in 22 modules depend only on propext, Classical.choice, Quot.sound (or on no axioms)`
- leanchecker.txt: `RESULT: 24 of 24 modules replayed through the kernel, 0 failures`

Why a zip and not the extracted files: the artifact's generated `KernelCertificateAudit.lean`
has no module header and is not a built module, so committing it extracted would put an
unbuilt `.lean` file in the tree. The zip keeps every artifact file exactly as CI produced it.

The older certificate files elsewhere in certificates/ (run 43937807777) are unchanged and kept as history.
