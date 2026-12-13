import Mathlib

universe u

/-- Union extension of a hyperoperation in both arguments (Definition 1.1). -/
def NayakBirkhoff.hyperExtend {α : Type u} (j : α → α → Set α) (A B : Set α) : Set α :=
  {w | ∃ x ∈ A, ∃ y ∈ B, w ∈ j x y}

/-- Definition 1.2 with the set extensions made explicit. -/
structure NayakBirkhoff.StrongJoinHyperlattice (α : Type u) where
  nonempty : Nonempty α
  meet : α → α → α
  hjoin : α → α → Set α
  hjoin_nonempty : ∀ x y, (hjoin x y).Nonempty
  meet_idem : ∀ x, meet x x = x
  hjoin_diag : ∀ x, x ∈ hjoin x x
  meet_assoc : ∀ x y z, meet (meet x y) z = meet x (meet y z)
  hjoin_assoc : ∀ x y z, NayakBirkhoff.hyperExtend hjoin (hjoin x y) {z} =
    NayakBirkhoff.hyperExtend hjoin {x} (hjoin y z)
  meet_comm : ∀ x y, meet x y = meet y x
  hjoin_comm : ∀ x y, hjoin x y = hjoin y x
  absorb_meet : ∀ x y, x ∈ Set.image2 meet {x} (hjoin x y)
  absorb_hjoin : ∀ x y, x ∈ hjoin x (meet x y)
  strong : ∀ x y, y ∈ hjoin x y → meet x y = x

@[instance_reducible]
def NayakBirkhoff.StrongJoinHyperlattice.meetOrder {α : Type u}
    (H : NayakBirkhoff.StrongJoinHyperlattice α) : PartialOrder α where
  le x y := H.meet x y = x
  le_refl := H.meet_idem
  le_trans x y z hxy hyz := by
    change H.meet x y = x at hxy
    change H.meet y z = y at hyz
    calc
      H.meet x z = H.meet (H.meet x y) z := by rw [hxy]
      _ = H.meet x (H.meet y z) := H.meet_assoc x y z
      _ = x := by rw [hyz, hxy]
  le_antisymm x y hxy hyx := by
    change H.meet x y = x at hxy
    change H.meet y x = y at hyx
    exact hxy.symm.trans ((H.meet_comm x y).trans hyx)

/-- The nonempty, operation-closed, order-convex sets of Definitions 1.3 and 1.10. -/
def NayakBirkhoff.CS {α : Type u} (H : NayakBirkhoff.StrongJoinHyperlattice α) : Type u :=
  letI := H.meetOrder
  {S : Set α // S.Nonempty ∧
    (∀ x ∈ S, ∀ y ∈ S, H.meet x y ∈ S ∧ H.hjoin x y ⊆ S) ∧ Set.OrdConnected S}

/-- Both original Birkhoff clauses have an element of A below an element of B. -/
def NayakBirkhoff.birkhoffLE {α : Type u} (H : NayakBirkhoff.StrongJoinHyperlattice α) (A B : NayakBirkhoff.CS H) : Prop :=
  letI := H.meetOrder
  (∀ a ∈ A.val, ∃ b ∈ B.val, a ≤ b) ∧
  (∀ b ∈ B.val, ∃ a ∈ A.val, a ≤ b)

/-- The partial order of Proposition 3.1, derived from the original axioms. -/
@[instance_reducible]
def NayakBirkhoff.birkhoffOrder {α : Type u} (H : NayakBirkhoff.StrongJoinHyperlattice α) :
    PartialOrder (NayakBirkhoff.CS H) where
  le := NayakBirkhoff.birkhoffLE H
  le_refl A := by
    letI := H.meetOrder
    change NayakBirkhoff.birkhoffLE H A A
    unfold NayakBirkhoff.birkhoffLE
    exact ⟨fun a ha => ⟨a, ha, le_rfl⟩, fun a ha => ⟨a, ha, le_rfl⟩⟩
  le_trans A B C hAB hBC := by
    letI := H.meetOrder
    change NayakBirkhoff.birkhoffLE H A B at hAB
    change NayakBirkhoff.birkhoffLE H B C at hBC
    change NayakBirkhoff.birkhoffLE H A C
    unfold NayakBirkhoff.birkhoffLE at hAB hBC ⊢
    constructor
    · intro a ha
      obtain ⟨b, hb, hab⟩ := hAB.1 a ha
      obtain ⟨c, hc, hbc⟩ := hBC.1 b hb
      exact ⟨c, hc, le_trans hab hbc⟩
    · intro c hc
      obtain ⟨b, hb, hbc⟩ := hBC.2 c hc
      obtain ⟨a, ha, hab⟩ := hAB.2 b hb
      exact ⟨a, ha, le_trans hab hbc⟩
  le_antisymm A B hAB hBA := by
    letI := H.meetOrder
    change NayakBirkhoff.birkhoffLE H A B at hAB
    change NayakBirkhoff.birkhoffLE H B A at hBA
    unfold NayakBirkhoff.birkhoffLE at hAB hBA
    apply Subtype.ext
    apply Set.ext
    intro x
    constructor
    · intro hx
      obtain ⟨l, hl, hlx⟩ := hBA.2 x hx
      obtain ⟨r, hr, hxr⟩ := hAB.1 x hx
      exact B.property.2.2.out hl hr ⟨hlx, hxr⟩
    · intro hx
      obtain ⟨l, hl, hlx⟩ := hAB.2 x hx
      obtain ⟨r, hr, hxr⟩ := hBA.1 x hx
      exact A.property.2.2.out hl hr ⟨hlx, hxr⟩

/-- The conjecture in §5 at an arbitrary carrier universe. -/
def wishpool_target_prop : Prop :=
  ∀ (α : Type u) (H : NayakBirkhoff.StrongJoinHyperlattice α),
    letI := NayakBirkhoff.birkhoffOrder H
    ∀ X Y : NayakBirkhoff.CS H,
      (∃ M, IsGLB ({X, Y} : Set (NayakBirkhoff.CS H)) M) ∧
      (∃ J, IsLUB ({X, Y} : Set (NayakBirkhoff.CS H)) J)
