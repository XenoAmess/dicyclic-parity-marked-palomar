# Counting marked subspaces and bounding the moments

Jin Xu · [Subgroup Permutability in Generalized Dicyclic Groups and Parity Limits](https://doi.org/10.5281/zenodo.25646228) · [ORCID](https://orcid.org/0009-0006-3097-0405)

Additional proof snapshot for preprint v1. These files extend the Lean proofs available in the original archive.

This project covers conditional uniformity and quotient intersections, the count of marked superspaces, the lifting condition and a uniform Gaussian moment bound under a counting hypothesis.

Lean 4.37.1 with Std. Run `lake build Solution` and `lake comparator --json`.
Solution contains complete proofs for the statements listed below.
Challenge contains only statements with placeholders and their underlying definitions.
The comparator checks the named types and the actual proofs. A preflight is separate from registration.
Jin Xu planned the research, participated in formalization and checked the results. OpenAI Codex assisted in mathematical reasoning, writing, Lean proofs, testing and statement preparation.

## Targets for comparison

### Groups

[Dicyclic.Inversion.Base.minus](Foundations.lean#L635), [Dicyclic.Inversion.inner_sub](Foundations.lean#L655), [Dicyclic.Inversion.squareSpan_base](Foundations.lean#L852), [Dicyclic.Inversion.Projection.map_zero](Foundations.lean#L923), [Dicyclic.Inversion.Projection.map_neg](Foundations.lean#L926), [Dicyclic.Inversion.Projection.pre_base](Foundations.lean#L937), [Dicyclic.Inversion.Projection.image_base](Foundations.lean#L953), [Dicyclic.Inversion.Projection.label_eq_iff](Foundations.lean#L1014), [Dicyclic.Inversion.Base.int_mem](Foundations.lean#L1095), [Dicyclic.Inversion.Base.coset_eq_iff](Foundations.lean#L1169), [Dicyclic.Inversion.Base.join](Foundations.lean#L1184), [Dicyclic.Inversion.Base.left_in](Foundations.lean#L1193), [Dicyclic.Inversion.Base.right_in](Foundations.lean#L1196), [Dicyclic.Inversion.Base.join_le_iff](Foundations.lean#L1199), [Dicyclic.Inversion.Base.project_add](Foundations.lean#L1211), [Dicyclic.Inversion.Base.project_onto](Foundations.lean#L1215), [Dicyclic.Inversion.Projection.extLabel_injective](Foundations.lean#L1246), [Dicyclic.Inversion.Projection.extLabel_permutes_iff](Foundations.lean#L1254), [Dicyclic.Inversion.Lattice.up](Foundations.lean#L1358), [Dicyclic.Inversion.Lattice.Presentation.related_range](Foundations.lean#L1384), [Dicyclic.Inversion.Lattice.Presentation.down](Foundations.lean#L1430), [Dicyclic.Inversion.Lattice.inner_cyclic_iff](Foundations.lean#L1649)

### Flags

[Dicyclic.Flags.move_base](Foundations.lean#L2001), [Dicyclic.Flags.move_dbl](Foundations.lean#L2017), [Dicyclic.Flags.move_soc](Foundations.lean#L2027)

### GroupTypes

[Dicyclic.Types.prune](Foundations.lean#L2146), [Dicyclic.Types.masks_cover](Foundations.lean#L2180)

### FlagCount

[Dicyclic.Flags.outside](Solution.lean#L2214)

### RelativeFlags

[Dicyclic.RelativeFlags.sum_size](Solution.lean#L4706), [Dicyclic.RelativeFlags.sum_dim](Solution.lean#L4741), [Dicyclic.RelativeFlags.relative_count](Solution.lean#L4751), [Dicyclic.RelativeFlags.flags_through_iff](Solution.lean#L4760), [Dicyclic.RelativeFlags.flags_through](Solution.lean#L4774), [Dicyclic.RelativeFlags.conditional_uniform](Solution.lean#L4796), [Dicyclic.RelativeFlags.through_count](Solution.lean#L4828), [Dicyclic.RelativeFlags.incidences](Solution.lean#L4866), [Dicyclic.RelativeFlags.total_incidences](Solution.lean#L4896), [Dicyclic.RelativeFlags.bad_le](Solution.lean#L4917), [Dicyclic.RelativeFlags.difference_pow](Solution.lean#L4936), [Dicyclic.RelativeFlags.union_bound](Solution.lean#L4941), [Dicyclic.RelativeFlags.modular](Solution.lean#L4955), [Dicyclic.RelativeFlags.meet_common](Solution.lean#L4968), [Dicyclic.RelativeFlags.quotient_identity](Solution.lean#L4975), [Dicyclic.RelativeFlags.quotient_intersection](Solution.lean#L4981), [Dicyclic.RelativeFlags.common_dim](Solution.lean#L4996), [Dicyclic.RelativeFlags.quotient_law](Solution.lean#L5006), [Dicyclic.RelativeFlags.ratio_le](Solution.lean#L5039), [Dicyclic.RelativeFlags.ratio_error](Solution.lean#L5048), [Dicyclic.RelativeFlags.conditional_error](Solution.lean#L5066), [Dicyclic.RelativeFlags.replacement](Solution.lean#L5097)

### FlagMoments

[Dicyclic.FlagMoments.symmetry](Solution.lean#L5141), [Dicyclic.FlagMoments.gauss_impossible](Solution.lean#L5159), [Dicyclic.FlagMoments.choose](Solution.lean#L5167), [Dicyclic.FlagMoments.marks_count](Solution.lean#L5188), [Dicyclic.FlagMoments.marks_through](Solution.lean#L5209), [Dicyclic.FlagMoments.upper_count](Solution.lean#L5226), [Dicyclic.FlagMoments.upper_mean](Solution.lean#L5245), [Dicyclic.FlagMoments.extension](Solution.lean#L5257), [Dicyclic.FlagMoments.diff_contains](Solution.lean#L5297), [Dicyclic.FlagMoments.vanish_adjoin](Solution.lean#L5322), [Dicyclic.FlagMoments.translate_vanish](Solution.lean#L5344), [Dicyclic.FlagMoments.count_step](Solution.lean#L5382), [Dicyclic.FlagMoments.conditional_count](Solution.lean#L5432), [Dicyclic.FlagMoments.pair_lift_count](Solution.lean#L5499), [Dicyclic.FlagMoments.conditional_probability](Solution.lean#L5508)

### Tails

[Dicyclic.Tails.q_pos](Solution.lean#L5944), [Dicyclic.Tails.P_pos](Solution.lean#L5992)

### Variation

[Dicyclic.Variation.outside](Solution.lean#L7424)

### MomentTail

[Dicyclic.MomentTail.cell_bound](Solution.lean#L8635), [Dicyclic.MomentTail.exact_weight](Solution.lean#L8644), [Dicyclic.MomentTail.split_tilt](Solution.lean#L8652), [Dicyclic.MomentTail.dominated](Solution.lean#L8668), [Dicyclic.MomentTail.trim](Solution.lean#L8681), [Dicyclic.MomentTail.trimmed](Solution.lean#L8688), [Dicyclic.MomentTail.count_bound](Solution.lean#L8701), [Dicyclic.MomentTail.count_lower](Solution.lean#L8724), [Dicyclic.MomentTail.shift](Solution.lean#L8742), [Dicyclic.MomentTail.half_square](Solution.lean#L8751), [Dicyclic.MomentTail.exponent](Solution.lean#L8761), [Dicyclic.MomentTail.marked_bound](Solution.lean#L8781), [Dicyclic.MomentTail.denom_pos](Solution.lean#L8804), [Dicyclic.MomentTail.envelope_zero](Solution.lean#L8808), [Dicyclic.MomentTail.envelope_bound](Solution.lean#L8814), [Dicyclic.MomentTail.upper](Solution.lean#L8829), [Dicyclic.MomentTail.growth](Solution.lean#L8835), [Dicyclic.MomentTail.tail](Solution.lean#L8841), [Dicyclic.MomentTail.determinacy](Solution.lean#L8847)
