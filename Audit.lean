import Rainbow
import Lean

open Lean
set_option pp.funBinderTypes true

#print Rainbow.pairs
#print Rainbow.mass
#print Rainbow.Caps
#print Rainbow.Graph.Copy
#print Rainbow.Graph.Universal
#print Rainbow.Matches
#print Rainbow.Graph.HasCycle
#print Rainbow.Graph.Circuit
#print Rainbow.Graph.twiceEdges
#print Rainbow.Graph.OrderedSplit
#print Rainbow.Graph.DegeneracyTwo
#print Rainbow.scale
#print Rainbow.Cone.Centre
#print Rainbow.Cone.Pattern
#print Rainbow.Cone.Linear
#print Rainbow.Canopy.Light
#print Rainbow.Defect.TriangleFree
#print Rainbow.Defect.ThinRest
#print Rainbow.Defect.Leaves
#print Rainbow.Defect.charged
#print Rainbow.Defect.Account
#print Rainbow.Defect.NestedCuts
#print Rainbow.Defect.Reach
#print Rainbow.Defect.Supply
#print Rainbow.Defect.Views
#print Rainbow.Defect.loss
#print Rainbow.Defect.Incoming
#print Rainbow.Defect.Diverse
#print Rainbow.Defect.powerScale
#print Rainbow.Defect.TwoRoots
#print Rainbow.Defect.Clears
#print Rainbow.Defect.LinearGrowth
#print Rainbow.Defect.Gap
#print Rainbow.Defect.Superlinear
#print Rainbow.Joint.Slot
#print Rainbow.Joint.Sync
#print Rainbow.Overlap.Apex
#print Rainbow.Overlap.Bridge
#print Rainbow.Overlap.Back
#print Rainbow.Overlap.Branches
#print Rainbow.Overlap.RootCut
#print Rainbow.Overlap.Peak
#print Rainbow.Overlap.OverlapCut
#print Rainbow.Overlap.Positive
#print Rainbow.Overlap.Decides
#print Rainbow.Overlap.NoSeparation
#print Rainbow.Overlap.SimpleTest
#print Rainbow.Overlap.Highest
#print Rainbow.Overlap.Maxima
#print Rainbow.Overlap.Mixed
#print Rainbow.Overlap.Example.arc
#print Rainbow.Overlap.Example.G
#print Rainbow.Overlap.Example.A
#print Rainbow.Overlap.Example.B
#print Rainbow.Overlap.Example.X
#print Rainbow.Overlap.Example.side
#print Rainbow.Overlap.Variants.arc
#print Rainbow.Overlap.Variants.G

-- Rainbow.Basic

-- Rainbow.Counts
#check Rainbow.mem_pairs
#print axioms Rainbow.mem_pairs
#check Rainbow.mem_nbr
#print axioms Rainbow.mem_nbr
#check Rainbow.mass_mono
#print axioms Rainbow.mass_mono
#check Rainbow.Caps.sub
#print axioms Rainbow.Caps.sub
#check Rainbow.mass_sum
#print axioms Rainbow.mass_sum
#check Rainbow.mass_le
#print axioms Rainbow.mass_le
#check Rainbow.mass_bound
#print axioms Rainbow.mass_bound
#check Rainbow.mass_rows
#print axioms Rainbow.mass_rows
#check Rainbow.across
#print axioms Rainbow.across
#check Rainbow.degree_bound
#print axioms Rainbow.degree_bound
#check Rainbow.mass_drop
#print axioms Rainbow.mass_drop
#check Rainbow.remove_loss
#print axioms Rainbow.remove_loss

-- Rainbow.Spines
#check Rainbow.Book.mem_sel
#print axioms Rainbow.Book.mem_sel
#check Rainbow.Book.all_count
#print axioms Rainbow.Book.all_count
#check Rainbow.Book.smaller
#print axioms Rainbow.Book.smaller
#check Rainbow.Book.split_count
#print axioms Rainbow.Book.split_count
#check Rainbow.Book.swap_count
#print axioms Rainbow.Book.swap_count
#check Rainbow.Book.times
#print axioms Rainbow.Book.times
#check Rainbow.Book.below
#print axioms Rainbow.Book.below
#check Rainbow.Book.by_label
#print axioms Rainbow.Book.by_label
#check Rainbow.Book.freq_sum
#print axioms Rainbow.Book.freq_sum
#check Rainbow.Book.mem_pop
#print axioms Rainbow.Book.mem_pop
#check Rainbow.Book.pop_bound
#print axioms Rainbow.Book.pop_bound
#check Rainbow.Book.total_rows
#print axioms Rainbow.Book.total_rows
#check Rainbow.Book.both
#print axioms Rainbow.Book.both

-- Rainbow.SpineDegree
#check Rainbow.Book.count_same
#print axioms Rainbow.Book.count_same
#check Rainbow.Book.row_palette
#print axioms Rainbow.Book.row_palette
#check Rainbow.Book.few_light
#print axioms Rainbow.Book.few_light
#check Rainbow.Book.small_row
#print axioms Rainbow.Book.small_row

-- Rainbow.Tips
#check Rainbow.Book.bright_size
#print axioms Rainbow.Book.bright_size
#check Rainbow.Book.cap_many
#print axioms Rainbow.Book.cap_many
#check Rainbow.Book.star_fiber
#print axioms Rainbow.Book.star_fiber
#check Rainbow.Book.short_lists
#print axioms Rainbow.Book.short_lists
#check Rainbow.Book.unlisted
#print axioms Rainbow.Book.unlisted

-- Rainbow.Depth
#check Rainbow.Canopy.descend
#print axioms Rainbow.Canopy.descend
#check Rainbow.Canopy.obstruction
#print axioms Rainbow.Canopy.obstruction
#check Rainbow.Canopy.local_bound
#print axioms Rainbow.Canopy.local_bound
#check Rainbow.Canopy.fibres
#print axioms Rainbow.Canopy.fibres
#check Rainbow.Canopy.banned
#print axioms Rainbow.Canopy.banned
#check Rainbow.Canopy.light_cap
#print axioms Rainbow.Canopy.light_cap
#check Rainbow.Canopy.two_views
#print axioms Rainbow.Canopy.two_views
#check Rainbow.Canopy.one_view
#print axioms Rainbow.Canopy.one_view

-- Rainbow.Concentration
#check Rainbow.Canopy.heavy
#print axioms Rainbow.Canopy.heavy
#check Rainbow.Canopy.charge
#print axioms Rainbow.Canopy.charge
#check Rainbow.Canopy.mass_limit
#print axioms Rainbow.Canopy.mass_limit

-- Rainbow.ForkDepth
#check Rainbow.Defect.down
#print axioms Rainbow.Defect.down

-- Rainbow.DoubleView
#check Rainbow.Defect.double_view
#print axioms Rainbow.Defect.double_view

-- Rainbow.Profiles
#check Rainbow.Defect.many_diverse
#print axioms Rainbow.Defect.many_diverse

-- Rainbow.Selection
#check Rainbow.Defect.select_views
#print axioms Rainbow.Defect.select_views
#check Rainbow.Defect.pair_supply
#print axioms Rainbow.Defect.pair_supply

-- Rainbow.EmbedDefs
#check Rainbow.ring_next
#print axioms Rainbow.ring_next
#check Rainbow.Rings.info
#print axioms Rainbow.Rings.info
#check Rainbow.ForestOver.info
#print axioms Rainbow.ForestOver.info
#check Rainbow.ForestOver.mono
#print axioms Rainbow.ForestOver.mono
#check Rainbow.one_ring
#print axioms Rainbow.one_ring

-- Rainbow.EmbedRings
#check Rainbow.cyclic_copy_ring
#print axioms Rainbow.cyclic_copy_ring
#check Rainbow.RingSupply.spare
#print axioms Rainbow.RingSupply.spare
#check Rainbow.tint_eq
#print axioms Rainbow.tint_eq
#check Rainbow.place_rings
#print axioms Rainbow.place_rings

-- Rainbow.Embed
#check Rainbow.layer_nested
#print axioms Rainbow.layer_nested
#check Rainbow.layer_sub
#print axioms Rainbow.layer_sub
#check Rainbow.layer_next
#print axioms Rainbow.layer_next
#check Rainbow.place_forest
#print axioms Rainbow.place_forest
#check Rainbow.layer_mass
#print axioms Rainbow.layer_mass
#check Rainbow.layer_supply
#print axioms Rainbow.layer_supply
#check Rainbow.embed_pseudoforest
#print axioms Rainbow.embed_pseudoforest

-- Rainbow.Trail
#check Rainbow.mem_vert
#print axioms Rainbow.mem_vert
#check Rainbow.mem_link
#print axioms Rainbow.mem_link
#check Rainbow.verts_le
#print axioms Rainbow.verts_le
#check Rainbow.links_le
#print axioms Rainbow.links_le
#check Rainbow.Trail.start
#print axioms Rainbow.Trail.start
#check Rainbow.snoc_old
#print axioms Rainbow.snoc_old
#check Rainbow.snoc_last
#print axioms Rainbow.snoc_last
#check Rainbow.add_inj
#print axioms Rainbow.add_inj
#check Rainbow.Trail.diff_snoc
#print axioms Rainbow.Trail.diff_snoc
#check Rainbow.Trail.step
#print axioms Rainbow.Trail.step
#check Rainbow.Trail.close
#print axioms Rainbow.Trail.close
#check Rainbow.verts_snoc
#print axioms Rainbow.verts_snoc
#check Rainbow.links_snoc
#print axioms Rainbow.links_snoc
#check Rainbow.Trail.clean
#print axioms Rainbow.Trail.clean
#check Rainbow.RingIn.mono
#print axioms Rainbow.RingIn.mono

-- Rainbow.EmbedGraph
#check Rainbow.Graph.degree_two
#print axioms Rainbow.Graph.degree_two
#check Rainbow.Graph.find_cycle
#print axioms Rainbow.Graph.find_cycle
#check Rainbow.Graph.Circuit.sub
#print axioms Rainbow.Graph.Circuit.sub
#check Rainbow.Graph.Circuit.arc
#print axioms Rainbow.Graph.Circuit.arc
#check Rainbow.Graph.Circuit.two
#print axioms Rainbow.Graph.Circuit.two
#check Rainbow.Graph.Circuit.neighbors
#print axioms Rainbow.Graph.Circuit.neighbors
#check Rainbow.Graph.Circuit.exhaust
#print axioms Rainbow.Graph.Circuit.exhaust
#check Rainbow.Graph.Circuit.avoid
#print axioms Rainbow.Graph.Circuit.avoid
#check Rainbow.Graph.orient_regular
#print axioms Rainbow.Graph.orient_regular
#check Rainbow.Graph.orient
#print axioms Rainbow.Graph.orient
#check Rainbow.Graph.oriented
#print axioms Rainbow.Graph.oriented

-- Rainbow.Star
#check Rainbow.Sparse.used
#print axioms Rainbow.Sparse.used
#check Rainbow.Sparse.room
#print axioms Rainbow.Sparse.room
#check Rainbow.fresh
#print axioms Rainbow.fresh
#check Rainbow.next_trail
#print axioms Rainbow.next_trail
#check Rainbow.Sparse.path
#print axioms Rainbow.Sparse.path
#check Rainbow.collision
#print axioms Rainbow.collision
#check Rainbow.Sparse.cycle
#print axioms Rainbow.Sparse.cycle
#check Rainbow.big_star
#print axioms Rainbow.big_star

-- Rainbow.Peel
#check Rainbow.low
#print axioms Rainbow.low
#check Rainbow.core_loss
#print axioms Rainbow.core_loss
#check Rainbow.peel
#print axioms Rainbow.peel

-- Rainbow.Return
#check Rainbow.deep_sub
#print axioms Rainbow.deep_sub
#check Rainbow.deep_loss
#print axioms Rainbow.deep_loss
#check Rainbow.step_out
#print axioms Rainbow.step_out
#check Rainbow.return_path
#print axioms Rainbow.return_path
#check Rainbow.seed
#print axioms Rainbow.seed
#check Rainbow.return_forced
#print axioms Rainbow.return_forced
#check Rainbow.square_low
#print axioms Rainbow.square_low

-- Rainbow.Harmonic
#check Rainbow.harmonic
#print axioms Rainbow.harmonic

-- Rainbow.Delete
#check Rainbow.charge
#print axioms Rainbow.charge
#check Rainbow.square_delete
#print axioms Rainbow.square_delete
#check Rainbow.forbidden_clean
#print axioms Rainbow.forbidden_clean
#check Rainbow.find_red
#print axioms Rainbow.find_red
#check Rainbow.cycle_delete
#print axioms Rainbow.cycle_delete

-- Rainbow.Finite
#check Rainbow.square_bound
#print axioms Rainbow.square_bound
#check Rainbow.square
#print axioms Rainbow.square
#check Rainbow.cycle_bound
#print axioms Rainbow.cycle_bound
#check Rainbow.bound_mono
#print axioms Rainbow.bound_mono
#check Rainbow.protected_ring
#print axioms Rainbow.protected_ring
#check Rainbow.force
#print axioms Rainbow.force

-- Rainbow.UpperPlan

-- Rainbow.UpperCuts
#check Rainbow.Cuts.refund
#print axioms Rainbow.Cuts.refund
#check Rainbow.Cuts.spent
#print axioms Rainbow.Cuts.spent
#check Rainbow.Cuts.afford
#print axioms Rainbow.Cuts.afford
#check Rainbow.Cuts.splitCut
#print axioms Rainbow.Cuts.splitCut
#check Rainbow.Cuts.star
#print axioms Rainbow.Cuts.star
#check Rainbow.Cuts.pull
#print axioms Rainbow.Cuts.pull
#check Rainbow.Cuts.pullMany
#print axioms Rainbow.Cuts.pullMany
#check Rainbow.Cuts.base
#print axioms Rainbow.Cuts.base
#check Rainbow.Cuts.emptyReady
#print axioms Rainbow.Cuts.emptyReady
#check Rainbow.Cuts.manyZero
#print axioms Rainbow.Cuts.manyZero
#check Rainbow.Cuts.manyOne
#print axioms Rainbow.Cuts.manyOne
#check Rainbow.Cuts.stepEdges
#print axioms Rainbow.Cuts.stepEdges
#check Rainbow.Cuts.twice
#print axioms Rainbow.Cuts.twice
#check Rainbow.Cuts.cross
#print axioms Rainbow.Cuts.cross
#check Rainbow.Cuts.least
#print axioms Rainbow.Cuts.least
#check Rainbow.Cuts.clusters
#print axioms Rainbow.Cuts.clusters
#check Rainbow.Cuts.stars
#print axioms Rainbow.Cuts.stars

-- Rainbow.UpperSplit
#check Rainbow.Cuts.splitSize
#print axioms Rainbow.Cuts.splitSize

-- Rainbow.UpperPotential
#check Rainbow.Cuts.save
#print axioms Rainbow.Cuts.save
#check Rainbow.Cuts.progress
#print axioms Rainbow.Cuts.progress

-- Rainbow.UpperGrowth
#check Rainbow.Cuts.grow
#print axioms Rainbow.Cuts.grow
#check Rainbow.Cuts.mass_le
#print axioms Rainbow.Cuts.mass_le
#check Rainbow.Cuts.total_le
#print axioms Rainbow.Cuts.total_le
#check Rainbow.Cuts.mass_spend
#print axioms Rainbow.Cuts.mass_spend
#check Rainbow.Cuts.stillLarge
#print axioms Rainbow.Cuts.stillLarge
#check Rainbow.Cuts.trim
#print axioms Rainbow.Cuts.trim
#check Rainbow.Cuts.reserve
#print axioms Rainbow.Cuts.reserve
#check Rainbow.Cuts.exactOrder
#print axioms Rainbow.Cuts.exactOrder
#check Rainbow.Cuts.extend
#print axioms Rainbow.Cuts.extend

-- Rainbow.Upper
#check Rainbow.Cuts.parameters
#print axioms Rainbow.Cuts.parameters
#check Rainbow.upper
#print axioms Rainbow.upper

-- Rainbow.Budget
#check Rainbow.scale_large
#print axioms Rainbow.scale_large
#check Rainbow.budget_of_divisors
#print axioms Rainbow.budget_of_divisors
#check Rainbow.eventual_budget
#print axioms Rainbow.eventual_budget
#check Rainbow.square_budget
#print axioms Rainbow.square_budget
#check Rainbow.strong_budget
#print axioms Rainbow.strong_budget

-- Rainbow.Realize
#check Rainbow.Realization.glue_sym
#print axioms Rainbow.Realization.glue_sym
#check Rainbow.Realization.glue_mass
#print axioms Rainbow.Realization.glue_mass
#check Rainbow.Realization.glue_cycle
#print axioms Rainbow.Realization.glue_cycle
#check Rainbow.Realization.on_set
#print axioms Rainbow.Realization.on_set
#check Rainbow.realize
#print axioms Rainbow.realize

-- Rainbow.Threshold
#check Rainbow.RingIn.copy
#print axioms Rainbow.RingIn.copy
#check Rainbow.family_budget
#print axioms Rainbow.family_budget
#check Rainbow.pseudoforest_divisor
#print axioms Rainbow.pseudoforest_divisor
#check Rainbow.pseudoforest_lower
#print axioms Rainbow.pseudoforest_lower
#check Rainbow.square_lower
#print axioms Rainbow.square_lower
#check Rainbow.cyclic_upper
#print axioms Rainbow.cyclic_upper
#check Rainbow.pseudoforest_threshold
#print axioms Rainbow.pseudoforest_threshold
#check Rainbow.cycle_threshold
#print axioms Rainbow.cycle_threshold
#check Rainbow.square_threshold
#print axioms Rainbow.square_threshold

-- Rainbow.Graph
#check Rainbow.Graph.copy_iff
#print axioms Rainbow.Graph.copy_iff
#check Rainbow.Graph.universal_iff
#print axioms Rainbow.Graph.universal_iff
#check Rainbow.Graph.threshold
#print axioms Rainbow.Graph.threshold
#check Rainbow.Graph.edge_insert
#print axioms Rainbow.Graph.edge_insert
#check Rainbow.Graph.connected_sparse
#print axioms Rainbow.Graph.connected_sparse
#check Rainbow.Graph.dense_cycle
#print axioms Rainbow.Graph.dense_cycle
#check Rainbow.Graph.unicyclic_threshold
#print axioms Rainbow.Graph.unicyclic_threshold

-- Rainbow.AnyBudget
#check Rainbow.any_budget
#print axioms Rainbow.any_budget

-- Rainbow.Simultaneous
#check Rainbow.witness
#print axioms Rainbow.witness
#check Rainbow.square_witness
#print axioms Rainbow.square_witness
#check Rainbow.simultaneous
#print axioms Rainbow.simultaneous

-- Rainbow.Quota
#check Rainbow.Canopy.fourth
#print axioms Rainbow.Canopy.fourth
#check Rainbow.Canopy.fan_distribute
#print axioms Rainbow.Canopy.fan_distribute
#check Rainbow.Canopy.forcing
#print axioms Rainbow.Canopy.forcing

-- Rainbow.ClearDefs

-- Rainbow.TwoEmbed
#check Rainbow.Defect.two_embed
#print axioms Rainbow.Defect.two_embed

-- Rainbow.ForcePairs
#check Rainbow.Defect.powerScale_pow
#print axioms Rainbow.Defect.powerScale_pow
#check Rainbow.Defect.force_pair
#print axioms Rainbow.Defect.force_pair
#check Rainbow.Defect.force_all
#print axioms Rainbow.Defect.force_all

-- Rainbow.Saturation
#check Rainbow.Cone.suffix
#print axioms Rainbow.Cone.suffix
#check Rainbow.Cone.saturation
#print axioms Rainbow.Cone.saturation

-- Rainbow.Clearing
#check Rainbow.Defect.clearing_dominates
#print axioms Rainbow.Defect.clearing_dominates
#check Rainbow.Defect.clearing
#print axioms Rainbow.Defect.clearing

-- Rainbow.Deficit
#check Rainbow.Defect.nested_cuts
#print axioms Rainbow.Defect.nested_cuts
#check Rainbow.Defect.deficit_budget
#print axioms Rainbow.Defect.deficit_budget
#check Rainbow.Defect.peak_cut
#print axioms Rainbow.Defect.peak_cut

-- Rainbow.Rectangle
#check Rainbow.Rectangle.mem_live
#print axioms Rainbow.Rectangle.mem_live
#check Rainbow.Rectangle.total_live
#print axioms Rainbow.Rectangle.total_live
#check Rainbow.Rectangle.debit
#print axioms Rainbow.Rectangle.debit
#check Rainbow.Rectangle.fill
#print axioms Rainbow.Rectangle.fill

-- Rainbow.Unequal
#check Rainbow.Unequal.debit
#print axioms Rainbow.Unequal.debit

-- Rainbow.RowShares
#check Rainbow.Unequal.assign
#print axioms Rainbow.Unequal.assign
#check Rainbow.Unequal.rows
#print axioms Rainbow.Unequal.rows

-- Rainbow.BookGraph
#check Rainbow.Book.simple
#print axioms Rainbow.Book.simple
#check Rainbow.Book.diamond_graph
#print axioms Rainbow.Book.diamond_graph
#check Rainbow.Book.from_pack
#print axioms Rainbow.Book.from_pack
#check Rainbow.Book.to_page
#print axioms Rainbow.Book.to_page
#check Rainbow.Book.page_ring
#print axioms Rainbow.Book.page_ring

-- Rainbow.Packing
#check Rainbow.Book.extend
#print axioms Rainbow.Book.extend
#check Rainbow.Book.transversal
#print axioms Rainbow.Book.transversal
#check Rainbow.Book.spine_cover
#print axioms Rainbow.Book.spine_cover
#check Rainbow.Book.crossing
#print axioms Rainbow.Book.crossing

-- Rainbow.Shield
#check Rainbow.Book.Touch.flip
#print axioms Rainbow.Book.Touch.flip
#check Rainbow.Book.no_three
#print axioms Rainbow.Book.no_three
#check Rainbow.Book.paint_sym
#print axioms Rainbow.Book.paint_sym
#check Rainbow.Book.protected_paint
#print axioms Rainbow.Book.protected_paint

-- Rainbow.Charges
#check Rainbow.Book.mass_eq
#print axioms Rainbow.Book.mass_eq
#check Rainbow.Book.twice_forward
#print axioms Rainbow.Book.twice_forward
#check Rainbow.Book.internal
#print axioms Rainbow.Book.internal
#check Rainbow.Book.total_price
#print axioms Rainbow.Book.total_price
#check Rainbow.Book.price_cap
#print axioms Rainbow.Book.price_cap
#check Rainbow.Book.star_price
#print axioms Rainbow.Book.star_price

-- Rainbow.Payments
#check Rainbow.Book.pay
#print axioms Rainbow.Book.pay
#check Rainbow.Book.row_ok
#print axioms Rainbow.Book.row_ok
#check Rainbow.Book.collect
#print axioms Rainbow.Book.collect

-- Rainbow.Paired
#check Rainbow.Book.paint_mass
#print axioms Rainbow.Book.paint_mass
#check Rainbow.Book.paired
#print axioms Rainbow.Book.paired

-- Rainbow.PaintRows
#check Rainbow.Unequal.construct
#print axioms Rainbow.Unequal.construct
#check Rainbow.Unequal.transport
#print axioms Rainbow.Unequal.transport

-- Rainbow.Nested
#check Rainbow.Nested.allocate
#print axioms Rainbow.Nested.allocate

-- Rainbow.Criteria

-- Rainbow.LinearLower
#check Rainbow.Graph.copy_of_degrees
#print axioms Rainbow.Graph.copy_of_degrees
#check Rainbow.Graph.linear_lower
#print axioms Rainbow.Graph.linear_lower

-- Rainbow.Ordered
#check Rainbow.Graph.OrderedSplit.split
#print axioms Rainbow.Graph.OrderedSplit.split
#check Rainbow.Graph.ordered_of_copy
#print axioms Rainbow.Graph.ordered_of_copy
#check Rainbow.Graph.simultaneous_ordered
#print axioms Rainbow.Graph.simultaneous_ordered
#check Rainbow.Graph.ordered_upper
#print axioms Rainbow.Graph.ordered_upper
#check Rainbow.Graph.ordered_threshold
#print axioms Rainbow.Graph.ordered_threshold

-- Rainbow.Forcing
#check Rainbow.Cone.pattern_of_copy
#print axioms Rainbow.Cone.pattern_of_copy
#check Rainbow.Cone.simultaneous
#print axioms Rainbow.Cone.simultaneous
#check Rainbow.Cone.exclude
#print axioms Rainbow.Cone.exclude
#check Rainbow.Cone.threshold
#print axioms Rainbow.Cone.threshold
#check Rainbow.Cone.noncone
#print axioms Rainbow.Cone.noncone

-- Rainbow.DeficitTest
#check Rainbow.Defect.simultaneous_cuts
#print axioms Rainbow.Defect.simultaneous_cuts
#check Rainbow.Defect.failed_cuts
#print axioms Rainbow.Defect.failed_cuts
#check Rainbow.Defect.deficit_linear
#print axioms Rainbow.Defect.deficit_linear
#check Rainbow.Defect.deficit_two
#print axioms Rainbow.Defect.deficit_two

-- Rainbow.Boundary
#check Rainbow.Defect.pair_lower
#print axioms Rainbow.Defect.pair_lower
#check Rainbow.Defect.pair_gap
#print axioms Rainbow.Defect.pair_gap
#check Rainbow.Defect.Gap.super
#print axioms Rainbow.Defect.Gap.super
#check Rainbow.Defect.Superlinear.excludes
#print axioms Rainbow.Defect.Superlinear.excludes
#check Rainbow.Defect.linear_of_two
#print axioms Rainbow.Defect.linear_of_two
#check Rainbow.Defect.obstruction
#print axioms Rainbow.Defect.obstruction
#check Rainbow.Defect.boundary
#print axioms Rainbow.Defect.boundary

-- Rainbow.Reverse
#check Rainbow.Overlap.pattern_of_copy
#print axioms Rainbow.Overlap.pattern_of_copy
#check Rainbow.Overlap.reverse_realization
#print axioms Rainbow.Overlap.reverse_realization

-- Rainbow.Bridge
#check Rainbow.Overlap.bridge_pair
#print axioms Rainbow.Overlap.bridge_pair
#check Rainbow.Overlap.apex_gap
#print axioms Rainbow.Overlap.apex_gap

-- Rainbow.Branches
#check Rainbow.Overlap.extend_branches
#print axioms Rainbow.Overlap.extend_branches

-- Rainbow.Roots
#check Rainbow.Overlap.Peak.left
#print axioms Rainbow.Overlap.Peak.left
#check Rainbow.Overlap.shape
#print axioms Rainbow.Overlap.shape

-- Rainbow.Classification
#check Rainbow.Overlap.no_overlap
#print axioms Rainbow.Overlap.no_overlap
#check Rainbow.Overlap.apex_clears
#print axioms Rainbow.Overlap.apex_clears
#check Rainbow.Overlap.good_gap
#print axioms Rainbow.Overlap.good_gap
#check Rainbow.Overlap.derives
#print axioms Rainbow.Overlap.derives
#check Rainbow.Overlap.start_linear
#print axioms Rainbow.Overlap.start_linear
#check Rainbow.Overlap.get_back
#print axioms Rainbow.Overlap.get_back
#check Rainbow.Overlap.simple_good
#print axioms Rainbow.Overlap.simple_good
#check Rainbow.Overlap.inverse
#print axioms Rainbow.Overlap.inverse
#check Rainbow.Overlap.no_clear
#print axioms Rainbow.Overlap.no_clear
#check Rainbow.Overlap.boundary
#print axioms Rainbow.Overlap.boundary
#check Rainbow.Overlap.clean_boundary
#print axioms Rainbow.Overlap.clean_boundary

-- Rainbow.ReturnCut
#check Rainbow.Overlap.build_back
#print axioms Rainbow.Overlap.build_back

-- Rainbow.Maxima
#check Rainbow.Overlap.back_iff
#print axioms Rainbow.Overlap.back_iff
#check Rainbow.Overlap.highest
#print axioms Rainbow.Overlap.highest
#check Rainbow.Overlap.maxima_linear
#print axioms Rainbow.Overlap.maxima_linear
#check Rainbow.Overlap.identify
#print axioms Rainbow.Overlap.identify

-- Rainbow.Gluing
#check Rainbow.Overlap.separated_no_clear
#print axioms Rainbow.Overlap.separated_no_clear
#check Rainbow.Overlap.glue_leaves
#print axioms Rainbow.Overlap.glue_leaves
#check Rainbow.Overlap.noncentre_remains
#print axioms Rainbow.Overlap.noncentre_remains
#check Rainbow.Overlap.glue_obstruction
#print axioms Rainbow.Overlap.glue_obstruction
#check Rainbow.Overlap.glue_count
#print axioms Rainbow.Overlap.glue_count
#check Rainbow.Overlap.glue_dense
#print axioms Rainbow.Overlap.glue_dense

-- Rainbow.Slot

-- Rainbow.GlueSlot
#check Rainbow.Overlap.slot_centre
#print axioms Rainbow.Overlap.slot_centre
#check Rainbow.Overlap.glue_slot
#print axioms Rainbow.Overlap.glue_slot

-- Rainbow.Example
#check Rainbow.Overlap.Example.sym
#print axioms Rainbow.Overlap.Example.sym
#check Rainbow.Overlap.Example.loop
#print axioms Rainbow.Overlap.Example.loop
#check Rainbow.Overlap.Example.size
#print axioms Rainbow.Overlap.Example.size
#check Rainbow.Overlap.Example.parts
#print axioms Rainbow.Overlap.Example.parts
#check Rainbow.Overlap.Example.triangles
#print axioms Rainbow.Overlap.Example.triangles
#check Rainbow.Overlap.Example.blocked
#print axioms Rainbow.Overlap.Example.blocked
#check Rainbow.Overlap.Example.no_apex
#print axioms Rainbow.Overlap.Example.no_apex
#check Rainbow.Overlap.Example.slots
#print axioms Rainbow.Overlap.Example.slots
#check Rainbow.Overlap.Example.one_common
#print axioms Rainbow.Overlap.Example.one_common
#check Rainbow.Overlap.Example.degree
#print axioms Rainbow.Overlap.Example.degree
#check Rainbow.Overlap.Example.ordered
#print axioms Rainbow.Overlap.Example.ordered
#check Rainbow.Overlap.Example.separation
#print axioms Rainbow.Overlap.Example.separation

-- Rainbow.Mirror
#check Rainbow.Joint.reserve
#print axioms Rainbow.Joint.reserve

-- Rainbow.Staircase
#check Rainbow.Joint.staircase
#print axioms Rainbow.Joint.staircase

-- Rainbow.Sync
#check Rainbow.Joint.synchronize
#print axioms Rainbow.Joint.synchronize
#check Rainbow.Joint.pull_slot
#print axioms Rainbow.Joint.pull_slot

-- Rainbow.BridgeCase
#check Rainbow.Overlap.bridge_apex
#print axioms Rainbow.Overlap.bridge_apex
#check Rainbow.Overlap.bridge_boundary
#print axioms Rainbow.Overlap.bridge_boundary

-- Rainbow.Blocks
#check Rainbow.Overlap.together
#print axioms Rainbow.Overlap.together
#check Rainbow.Overlap.centre_leaves
#print axioms Rainbow.Overlap.centre_leaves
#check Rainbow.Overlap.block_inverse
#print axioms Rainbow.Overlap.block_inverse
#check Rainbow.Overlap.glued_boundary
#print axioms Rainbow.Overlap.glued_boundary
#check Rainbow.Overlap.rigid_boundary
#print axioms Rainbow.Overlap.rigid_boundary
#check Rainbow.Overlap.example_linear
#print axioms Rainbow.Overlap.example_linear

-- Rainbow.Variants
#check Rainbow.Overlap.Variants.sym
#print axioms Rainbow.Overlap.Variants.sym
#check Rainbow.Overlap.Variants.loop
#print axioms Rainbow.Overlap.Variants.loop
#check Rainbow.Overlap.Variants.data
#print axioms Rainbow.Overlap.Variants.data
#check Rainbow.Overlap.Variants.branches
#print axioms Rainbow.Overlap.Variants.branches
#check Rainbow.Overlap.Variants.back
#print axioms Rainbow.Overlap.Variants.back
#check Rainbow.Overlap.Variants.no_slot
#print axioms Rainbow.Overlap.Variants.no_slot
#check Rainbow.Overlap.Variants.linear
#print axioms Rainbow.Overlap.Variants.linear
#check Rainbow.Overlap.Variants.slots
#print axioms Rainbow.Overlap.Variants.slots
#check Rainbow.Overlap.Variants.ordered
#print axioms Rainbow.Overlap.Variants.ordered
#check Rainbow.Overlap.Variants.unresolved_test
#print axioms Rainbow.Overlap.Variants.unresolved_test
#check Rainbow.Overlap.Variants.remaining
#print axioms Rainbow.Overlap.Variants.remaining

-- Rainbow

run_cmd do
  let env ← getEnv
  let mut decls : Std.HashSet Name := {}
  for moduleName in env.header.moduleNames, info in env.header.moduleData do
    if (`Rainbow).isPrefixOf moduleName then
      for id in info.constNames do decls := decls.insert id
  if decls.isEmpty then throwError "Empty library"
  let action : CollectAxioms.M Unit := decls.toArray.forM CollectAxioms.collect
  let (_, state) := (action.run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unapproved axiom {ax}"
  logInfo m!"PASS transitive axiom audit for {decls.size} declarations, union {state.axioms}"
