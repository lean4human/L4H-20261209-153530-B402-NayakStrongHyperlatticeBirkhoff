-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S0.Certificates.Algebra.NayakStrongHyperlatticeRefutation

private def liftHyperlattice.{u} {α : Type}
    (H : D5.S0.Certificates.Algebra.NayakStrongHyperlatticeRefutation.StrongJoinHyperlattice α) :
    NayakBirkhoff.StrongJoinHyperlattice (ULift.{u} α) where
  nonempty := by
    obtain ⟨x⟩ := H.nonempty
    exact ⟨ULift.up x⟩
  meet x y := ULift.up (H.meet x.down y.down)
  hjoin x y := {w | w.down ∈ H.hjoin x.down y.down}
  hjoin_nonempty x y := by
    obtain ⟨w, hw⟩ := H.hjoin_nonempty x.down y.down
    exact ⟨ULift.up w, hw⟩
  meet_idem x := congrArg ULift.up (H.meet_idem x.down)
  hjoin_diag x := H.hjoin_diag x.down
  meet_assoc x y z := congrArg ULift.up (H.meet_assoc x.down y.down z.down)
  hjoin_assoc x y z := by
    apply Set.ext
    intro w
    have assoc :
        (∃ a ∈ H.hjoin x.down y.down, ∃ b : α, b = z.down ∧ w.down ∈ H.hjoin a b) ↔
          (∃ a : α, a = x.down ∧ ∃ b ∈ H.hjoin y.down z.down, w.down ∈ H.hjoin a b) := by
      change w.down ∈ D5.S0.Certificates.Algebra.NayakStrongHyperlatticeRefutation.hyperExtend H.hjoin
          (H.hjoin x.down y.down) {z.down} ↔
        w.down ∈ D5.S0.Certificates.Algebra.NayakStrongHyperlatticeRefutation.hyperExtend H.hjoin
          {x.down} (H.hjoin y.down z.down)
      rw [H.hjoin_assoc]
    change
      (∃ a : ULift.{u} α, a.down ∈ H.hjoin x.down y.down ∧
        ∃ b : ULift.{u} α, b = z ∧ w.down ∈ H.hjoin a.down b.down) ↔
      (∃ a : ULift.{u} α, a = x ∧
        ∃ b : ULift.{u} α, b.down ∈ H.hjoin y.down z.down ∧ w.down ∈ H.hjoin a.down b.down)
    constructor
    · rintro ⟨a, ha, b, hb, hw⟩
      subst b
      obtain ⟨a', ha', b', hb', hw'⟩ := assoc.mp ⟨a.down, ha, z.down, rfl, hw⟩
      subst a'
      exact ⟨x, rfl, ULift.up b', hb', hw'⟩
    · rintro ⟨a, ha, b, hb, hw⟩
      subst a
      obtain ⟨a', ha', b', hb', hw'⟩ := assoc.mpr ⟨x.down, rfl, b.down, hb, hw⟩
      subst b'
      exact ⟨ULift.up a', ha', z, rfl, hw'⟩
  meet_comm x y := congrArg ULift.up (H.meet_comm x.down y.down)
  hjoin_comm x y :=
    congrArg (fun S : Set α => {w : ULift.{u} α | w.down ∈ S}) (H.hjoin_comm x.down y.down)
  absorb_meet x y := by
    obtain ⟨a, ha, b, hb, hm⟩ := H.absorb_meet x.down y.down
    have haEq : a = x.down := ha
    subst a
    exact ⟨x, rfl, ULift.up b, hb, congrArg ULift.up hm⟩
  absorb_hjoin x y := H.absorb_hjoin x.down y.down
  strong x y hy := congrArg ULift.up (H.strong x.down y.down hy)

private theorem liftMeetLE.{u} {α : Type}
    (H : D5.S0.Certificates.Algebra.NayakStrongHyperlatticeRefutation.StrongJoinHyperlattice α)
    (x y : ULift.{u} α) :
    @LE.le _ (liftHyperlattice.{u} H).meetOrder.toLE x y ↔
      @LE.le _ H.meetOrder.toLE x.down y.down := by
  change (ULift.up (H.meet x.down y.down) = x) ↔ H.meet x.down y.down = x.down
  exact ⟨congrArg ULift.down, congrArg ULift.up⟩

private def liftCS.{u} {α : Type}
    {H : D5.S0.Certificates.Algebra.NayakStrongHyperlatticeRefutation.StrongJoinHyperlattice α}
    (A : D5.S0.Certificates.Algebra.NayakStrongHyperlatticeRefutation.CS H) :
    NayakBirkhoff.CS (liftHyperlattice.{u} H) := by
  refine ⟨{w | w.down ∈ A.val}, ?_, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := A.property.1
    exact ⟨ULift.up w, hw⟩
  · intro x hx y hy
    obtain ⟨hm, hj⟩ := A.property.2.1 x.down hx y.down hy
    exact ⟨hm, fun w hw => @hj w.down hw⟩
  · apply (@Set.ordConnected_def _ (liftHyperlattice.{u} H).meetOrder.toPreorder _).2
    intro x hx y hy z hz
    change z.down ∈ A.val
    exact @Set.OrdConnected.out _ H.meetOrder.toPreorder A.val A.property.2.2
      x.down hx y.down hy z.down
      ⟨(liftMeetLE H x z).mp hz.1, (liftMeetLE H z y).mp hz.2⟩

private def lowerCS.{u} {α : Type}
    {H : D5.S0.Certificates.Algebra.NayakStrongHyperlatticeRefutation.StrongJoinHyperlattice α}
    (A : NayakBirkhoff.CS (liftHyperlattice.{u} H)) :
    D5.S0.Certificates.Algebra.NayakStrongHyperlatticeRefutation.CS H := by
  refine ⟨{w | ULift.up w ∈ A.val}, ?_, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := A.property.1
    exact ⟨w.down, hw⟩
  · intro x hx y hy
    obtain ⟨hm, hj⟩ := A.property.2.1 (ULift.up x) hx (ULift.up y) hy
    exact ⟨hm, fun w hw => @hj (ULift.up w) hw⟩
  · apply (@Set.ordConnected_def _ H.meetOrder.toPreorder _).2
    intro x hx y hy z hz
    change ULift.up z ∈ A.val
    exact @Set.OrdConnected.out _ (liftHyperlattice.{u} H).meetOrder.toPreorder A.val
      A.property.2.2 (ULift.up x) hx (ULift.up y) hy (ULift.up z)
      ⟨(liftMeetLE.{u} H (ULift.up x) (ULift.up z)).mpr hz.1,
        (liftMeetLE.{u} H (ULift.up z) (ULift.up y)).mpr hz.2⟩

private theorem liftBirkhoffLE.{u} {α : Type}
    {H : D5.S0.Certificates.Algebra.NayakStrongHyperlatticeRefutation.StrongJoinHyperlattice α}
    (A B : D5.S0.Certificates.Algebra.NayakStrongHyperlatticeRefutation.CS H) :
    NayakBirkhoff.birkhoffLE (liftHyperlattice.{u} H) (liftCS A) (liftCS B) ↔
      D5.S0.Certificates.Algebra.NayakStrongHyperlatticeRefutation.birkhoffLE H A B := by
  constructor
  · intro h
    constructor
    · intro a ha
      obtain ⟨b, hb, hab⟩ := h.1 (ULift.up a) ha
      exact ⟨b.down, hb, (liftMeetLE H _ _).mp hab⟩
    · intro b hb
      obtain ⟨a, ha, hab⟩ := h.2 (ULift.up b) hb
      exact ⟨a.down, ha, (liftMeetLE H _ _).mp hab⟩
  · intro h
    constructor
    · intro a ha
      obtain ⟨b, hb, hab⟩ := h.1 (show a.down ∈ A.val from ha)
      exact ⟨ULift.up b, hb, (liftMeetLE H _ _).mpr hab⟩
    · intro b hb
      obtain ⟨a, ha, hab⟩ := h.2 (show b.down ∈ B.val from hb)
      exact ⟨ULift.up a, ha, (liftMeetLE H _ _).mpr hab⟩

private def liftOrderIso.{u} {α : Type}
    (H : D5.S0.Certificates.Algebra.NayakStrongHyperlatticeRefutation.StrongJoinHyperlattice α) :
    letI := D5.S0.Certificates.Algebra.NayakStrongHyperlatticeRefutation.birkhoffOrder H
    letI := NayakBirkhoff.birkhoffOrder (liftHyperlattice.{u} H)
    D5.S0.Certificates.Algebra.NayakStrongHyperlatticeRefutation.CS H ≃o
      NayakBirkhoff.CS (liftHyperlattice.{u} H) := by
  letI := D5.S0.Certificates.Algebra.NayakStrongHyperlatticeRefutation.birkhoffOrder H
  letI := NayakBirkhoff.birkhoffOrder (liftHyperlattice.{u} H)
  exact
    { toEquiv :=
        { toFun := liftCS
          invFun := lowerCS
          left_inv := fun A => Subtype.ext (Set.ext (fun _ => Iff.rfl))
          right_inv := fun A => Subtype.ext (Set.ext (fun _ => Iff.rfl)) }
      map_rel_iff' := by
        intro A B
        exact liftBirkhoffLE A B }

private theorem memMappedPair.{u} {P : Type} {Q : Type u} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (X Y Z : P) :
    e Z ∈ ({e X, e Y} : Set Q) ↔ Z ∈ ({X, Y} : Set P) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, e.injective.eq_iff]

private theorem pullbackPairGLB.{u} {P : Type} {Q : Type u} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (X Y : P) (M : Q) (hM : IsGLB ({e X, e Y} : Set Q) M) :
    IsGLB ({X, Y} : Set P) (e.symm M) := by
  constructor
  · intro Z hZ
    apply e.le_iff_le.mp
    rw [e.apply_symm_apply]
    exact hM.1 ((memMappedPair e X Y Z).mpr hZ)
  · intro W hW
    apply e.le_iff_le.mp
    rw [e.apply_symm_apply]
    apply hM.2
    intro Z hZ
    obtain ⟨Z', rfl⟩ := e.surjective Z
    exact e.le_iff_le.mpr (hW ((memMappedPair e X Y Z').mp hZ))

private theorem pullbackPairLUB.{u} {P : Type} {Q : Type u} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (X Y : P) (J : Q) (hJ : IsLUB ({e X, e Y} : Set Q) J) :
    IsLUB ({X, Y} : Set P) (e.symm J) := by
  constructor
  · intro Z hZ
    apply e.le_iff_le.mp
    rw [e.apply_symm_apply]
    exact hJ.1 ((memMappedPair e X Y Z).mpr hZ)
  · intro W hW
    apply e.le_iff_le.mp
    rw [e.apply_symm_apply]
    apply hJ.2
    intro Z hZ
    obtain ⟨Z', rfl⟩ := e.surjective Z
    exact e.le_iff_le.mpr (hW ((memMappedPair e X Y Z').mp hZ))

/-- A positive conjecture at any carrier universe would imply the refuted `Type 0` claim. -/
private theorem disproveTarget.{u} : ¬ wishpool_target_prop.{u} := by
  intro h
  apply D5.S0.Certificates.Algebra.NayakStrongHyperlatticeRefutation.result
  change D5.S0.Certificates.Algebra.NayakStrongHyperlatticeRefutation.claimAt.{0}
  intro α H
  letI := D5.S0.Certificates.Algebra.NayakStrongHyperlatticeRefutation.birkhoffOrder H
  letI := NayakBirkhoff.birkhoffOrder (liftHyperlattice.{u} H)
  intro X Y
  let e := liftOrderIso.{u} H
  obtain ⟨⟨M, hM⟩, ⟨J, hJ⟩⟩ := h (ULift.{u} α) (liftHyperlattice.{u} H) (e X) (e Y)
  exact ⟨⟨e.symm M, pullbackPairGLB e X Y M hM⟩, ⟨e.symm J, pullbackPairLUB e X Y J hJ⟩⟩

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  exact disproveTarget
