# History

## 14 December 2026

- The Lean formalization of the global and blockwise counts is complete. The [proof and audit files](https://github.com/jerome-queck/alperins-weight-conjecture/tree/bf31c196ad2f95fbc72e11436ffb99b8a9233dd0/lean) passed all 41 axiom checks. Lean and Nanoda accepted the same export of 31 results and their dependencies.
- [Block counts](lean/BlockCounts.lean) and [character sums](lean/CharacterSums.lean) give eight additional checks. They prove positivity, radical support and equivalence with the normalized character test. The library and [31-theorem export](reasoning_traces/research-record.md#verification-of-the-public-statements) are unchanged.
- [52d67ff](https://github.com/jerome-queck/alperins-weight-conjecture/commit/52d67ffd208bd9c6b7177397cea69eff52bba4cf) updated the three manuscripts to link to the [revised proof sources](https://github.com/jerome-queck/alperins-weight-conjecture/tree/4d7b8aa13f034973253d42368c015ec117dd351a/lean). The main paper specifies the universe used in the specialization to complex characters.
- [4d7b8aa](https://github.com/jerome-queck/alperins-weight-conjecture/commit/4d7b8aa13f034973253d42368c015ec117dd351a) revised the construction of [Bergman restriction](lean/AWC/TauRestriction.lean) using domination of measures directly. The [cochain construction](lean/AWC/TauCochains.lean) uses this map on chart overlaps. The 31 exported statements are unchanged. The proof terms have changed.
- [49aa39b](https://github.com/jerome-queck/alperins-weight-conjecture/commit/49aa39b71f59cedd3e44210c8f767d6ed14a4840) replaced the global manuscript with the [blockwise paper](alperins-weight-conjecture.pdf), revised the [geometric companion](preprints/generating-tuples/generating-tuples.pdf) and added [weighted covers](preprints/weighted-covers/weighted-covers.pdf). The [original manuscripts](https://github.com/jerome-queck/alperins-weight-conjecture/tree/f97b1c33bced66e9bd62c3dc742b6563cf400842) remain available.
- [The reader audit](lean/Audit.lean) now checks the ordinary count with the equality on the full center written out. The 31 exported declarations are unchanged.

## 13 December 2026

- [577f6c3](https://github.com/jerome-queck/alperins-weight-conjecture/commit/577f6c3d329b6340d13f926085720b71bf0adce5) published the numerical proof, including the simultaneous conjugacy relation on pairs and a declaration audit.
- [f8666a7](https://github.com/jerome-queck/alperins-weight-conjecture/commit/f8666a7a52f88b226c6fc2073e0be3a927b69bff) recorded the status before the first blockwise proof.
- [b9a82a5](https://github.com/jerome-queck/alperins-weight-conjecture/commit/b9a82a5495940a11c0b23fd5e7fef0f7a814da00) added the ordinary character formulation and expanded the audit to thirteen declarations.
- [03a10fb](https://github.com/jerome-queck/alperins-weight-conjecture/commit/03a10fb399590588c4b25221ffd9769128defbb9) added the standalone generating-tuple theorem and a Nanoda export checker.
- [f97b1c3](https://github.com/jerome-queck/alperins-weight-conjecture/commit/f97b1c33bced66e9bd62c3dc742b6563cf400842) published the [global paper and companion](https://github.com/jerome-queck/alperins-weight-conjecture/blob/f97b1c33bced66e9bd62c3dc742b6563cf400842/CONTENTS.md) with their TeX sources and a [research record](reasoning_traces/README.md).
- [5777c6e](https://github.com/jerome-queck/alperins-weight-conjecture/commit/5777c6e4b5c19ca7263097fc85b57dd129e18f56) added the [modular blockwise proof](lean/Block/Theorem.lean), the [membership tests](lean/Block/Statement.lean) and a nineteen-declaration export.
- [d667c42](https://github.com/jerome-queck/alperins-weight-conjecture/commit/d667c4207f3ef11d9c655c9a9425aa5f4cd53e34) added the [ordinary blockwise count](lean/Block/InductionTheorem.lean) and [uniqueness of the assigned block](lean/Block/Partition.lean) and expanded the audit to 31 declarations.
