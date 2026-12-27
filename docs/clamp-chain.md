# One contract across the clamp toolchain

The positive-ceiling precondition and the two result equivalences in the
[annotated source](https://github.com/ANRGUSC/rattle2rust/blob/7668a64592d44f03f52b8668e0fab11cb201fa6f/frontends/campaign7-clamp/clamp.rt)
are shared by the specification and RV32IM proofs. For a positive ceiling,
the unique result is the smaller of the request and ceiling. A zero ceiling
is outside the precondition.

| Layer | Evidence for this one function |
|---|---|
| AnTT specification | The [header replay](../campaign7/annotated-clamp/README.md) records six compiler-header statements, two scalar predicate equivalences and four original-clause laws. These counts describe distinct checks of the same contract. |
| Rattle MIR | The source digest, selected function ID, compiler revision and decoded MIR digest connect the header to the compiler output. This requires trust in the compiler and extraction steps. |
| RV32IM | The [joint theorem](https://github.com/ANRGUSC/rattle2rust/blob/7668a64592d44f03f52b8668e0fab11cb201fa6f/frontends/campaign7-clamp/JointClamp.lean) checks identity and proves modeled termination with the exported postcondition. Registers x10 and x11 supply the request and ceiling. The exported postcondition takes the result first. [Original proof run](https://github.com/ANRGUSC/rattle2rust/actions/runs/51980431080). |
| AArch64 | Unmeasured by this snapshot. A different ELF requires its own proof and calling convention. |

From the AnTT2Lean root, with the public Rattle2Rust revision checked out
in a sibling directory, run the following commands.

```sh
git -C ../rattle2rust rev-parse HEAD  # 7668a64592d44f03f52b8668e0fab11cb201fa6f
python -m bench.clamp_chain ../rattle2rust/frontends/campaign7-clamp
python -m unittest discover -s tests -p test_clamp_chain.py
```

The comparison checks the pinned metadata, original source, decoded MIR
bytes, selected header, generated Lean module and joint theorem file.
It compares header content hashes and scalar export identity across
records. The ELF digest is read from the pinned record. This command
neither rebuilds the ELF nor invokes Lean. To reproduce the proof use
the [joint replay instructions](https://github.com/ANRGUSC/rattle2rust/blob/7668a64592d44f03f52b8668e0fab11cb201fa6f/frontends/campaign7-clamp/README.md).
The results concern one leaf function and one modeled binary. They give
no estimate of coverage for other applications or hardware.

## Check a paired build

For both machine images use the [paired replay](https://github.com/ANRGUSC/rattle2rust/blob/a8d22d55cc42e5e7f7bfc7cad9af4a6ade1df9b2/frontends/arm64-clamp/README.md)
at Rattle2Rust revision `a8d22d55cc42e5e7f7bfc7cad9af4a6ade1df9b2`.
After that replay succeeds, run the following from AnTT2Lean in the same shell.

```sh
python -m bench.clamp_chain ../rattle2rust/frontends/campaign7-clamp --paired-output "$work/proof"
```

This mode also compares the generated header, both theorem files, MIR,
emitted Rust and both linked ELF files by digest. Swapping either ELF,
altering a byte or omitting an input prevents the paired report. A matching
directory could have been assembled without running Lean. Only the separate
proof replay checks the theorem.

The joint statement assumes matching unsigned arguments in the low 32 bits
of x0 and x1 on AArch64 and a0 and a1 on RV32, with positive ceiling.
ARM execution starts at 0x10000 with x30 distinct from the three instruction
addresses. For these inputs the models agree on the returned value and
satisfy the same exported postcondition. Adding a second machine image
does not increase the count of covered source specifications.
