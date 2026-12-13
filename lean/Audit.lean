import AWC.OrdinaryTheorem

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
