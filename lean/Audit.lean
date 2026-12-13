import AWC.Results

open AWC

universe u

example (p : ℕ) [Fact p.Prime] (k G : Type u) [Field k] [CharP k p] [IsAlgClosed k]
    [Group G] [Finite G] :
    Nat.card (SimpleClass k G) = Nat.card (Weight.Classes p k G) :=
  alperin_weight_pairs p k G

#check AWC.alperin_weight_pairs
#check AWC.alperin_weight_pair_bijection
#check AWC.alperin_weight_sum
#check AWC.alperin_weight_regular
#print axioms AWC.alperin_weight
#print axioms AWC.alperin_weight_card
#print axioms AWC.alperin_weight_bijection
#print axioms AWC.alperin_weight_sum
#print axioms AWC.alperin_weight_pairs
#print axioms AWC.alperin_weight_pair_bijection
#print axioms AWC.alperin_weight_regular

example (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G] :
    Nat.card (Regular p G) = Nat.card (Ordinary.Classes p ℂ G) :=
  alperin_weight_complex p G

#check AWC.alperin_weight_characters
#check AWC.alperin_weight_complex
#print axioms AWC.Ordinary.count
#print axioms AWC.alperin_weight_character_sum
#print axioms AWC.alperin_weight_characters
#print axioms AWC.alperin_weight_character_bijection
#print axioms AWC.alperin_weight_ordinary
#print axioms AWC.alperin_weight_complex

open scoped MonoidAlgebra

example (p : ℕ) [Fact p.Prime] (k G : Type u) [Field k] [CharP k p] [IsAlgClosed k]
    [Group G] [Finite G] (E : k[G]) (h : Block.IsBlock E) :
    Nat.card {X : SimpleClass k G // Block.Selected E X} =
      Nat.card {X : Weight.Classes p k G // Block.weightSelected h.central X} :=
  blockwise_alperin_weight p k G E h

#check AWC.central_idempotent_weight_card
#check AWC.blockwise_alperin_weight
#check AWC.blockwise_alperin_weight_bijection
#print axioms AWC.Block.weightSelected_iff_restriction
#print axioms AWC.Block.weightSelected_iff_brauer
#print axioms AWC.Block.Marked.criterion
#print axioms AWC.central_idempotent_weight_card
#print axioms AWC.blockwise_alperin_weight
#print axioms AWC.blockwise_alperin_weight_bijection
