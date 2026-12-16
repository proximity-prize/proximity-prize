import ProximityPrize.SubmissionLower.Link24Solve

/-! A canonical deletion set for an actual lower factor. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

/-- This part of the proof does not use higher contact. -/
local instance (priority := low) contactLink24Factor87 : ContactRegime87 := {tier := 0}

namespace Koala6979.Link24
noncomputable section

open Finset
open P1 (K)
open K1_13 (Row Geom atJet extend InBox Shape shape)
open K1_13_6 (toGeneric separant membershipTest markIdeal)
open K1_13_6_3 (SimpleCut)
open K1_13_7_2 (liftLower)
open Koala6978.Jet4.AlgGeo (totalDeriv)
open Koala6978.Jet4.Subcase2bCore (shape4)
open Part19 (Messages6979)
open Proof04 (deg idx rowMap)
open Join03 (Point Jets Word Messages mark Retains)
open Solve13 (unpaid success)
open Crit02 (lowerRate lowerSize)
open MvPolynomial (pderiv)
open scoped Classical ENat

variable {Γ Δ:Finset K} {s:Messages} {w:Word} {a:K}
  {F:Row 3} {g:Jets} {R:Row 4} {b j:ℕ}

/-- Success can be checked on the actual total derivative. In particular
there is no existential quantifier over auxiliary regular charts. -/
theorem Regular.success_iff (h:Regular F)
    (hb:0 < b) (ub:b ≤ 358) (hj:2 ≤ j) (uj:j ≤ 155)
    (db:F.totalDegree ≤ b) (dj:K1_13.indexDegree F ≤ j)
    (hf:atJet F (extend (s a)) = 0)
    (hd:atJet (pderiv 2 F) (extend (s a)) ≠ 0) :
    success w s a (component F) ↔
      Retains w (component F) ∧ test (totalDeriv F) ∉ component F ∧
      ∀ W,SimpleCut (totalDeriv F) (surface F) W → ¬ W ≤ markIdeal (extend (s a)):=by
  let G:=totalDeriv F
  letI hp:=h.minimal.isPrime
  have hz:=h.nonsplit hf hd
  have reg:atJet (separant G) (extend (s a)) ≠ 0:= (regular_at F _).mpr hd
  have mem:toGeneric G ∈ surface F:=
    (surface_row F G).mpr (h.span.le (Ideal.subset_span (by simp [G,row₁])))
  have e:toGeneric (membershipTest G) ∈ surface F ↔ test G ∈ component F:=
    surface_row _ _
  constructor
  · rintro ⟨_,sur,_,_,opened⟩
    have hG:=opened.transfer hz mem reg
    exact ⟨(Solve13.survivor_branch sur).retains,mt e.mpr hG.2.2.2.2.1,hG.2.2.2.2.2⟩
  rintro ⟨keep,out,no⟩
  obtain ⟨ht,hl⟩:=h.fibre hz
  have z:Proof06.Lift (component F) (surface F):=
    ⟨hz,Link24.over F,ht,hl.trans_lt (by exact_mod_cast (by decide:1 < K1.p))⟩
  have sur:Proof06.Survivor (Part21.U w) (component F):=by
    refine ⟨_,z,rfl,?_⟩
    intro r x hx
    exact (Koala6977.HigherDetect.sym_iff (P:=component F) (r:=r-3) (f:=x)).mpr
      (keep.span hp r hx)
  have box:InBox (shape G) ⟨600,400,100⟩:=
    Proof05.box_trans (flow_shape hb hj db dj)
      ⟨ub.trans (by decide),(Nat.succ_le_succ uj).trans (by decide),(by decide:1 ≤ 100)⟩
  exact ⟨h.witness hb ub hj uj db dj hf hd,sur,G,box,mem,h.invariant,
    Part26.branch_through_mark ((Link24.over F).trans_le (incidence hf hd)),reg,mt e.mp out,no⟩

theorem physical_degrees (rep:Proof05.Represents g (liftLower F)) :
    deg (rowMap F) = (shape4 g).b ∧ idx (rowMap F) = (shape4 g).j:=by
  have e:=Crit02.represents_shape rep
  rw [deg,idx,Proof04.rowMap_wt,Proof04.rowMap_wt,
    MvPolynomial.weightedTotalDegree_one,← K1_13_1.indexDegree_eq]
  exact ⟨(Crit02.lower_shape F).1.symm.trans (congrArg Shape.b e),
    (Crit02.lower_shape F).2.symm.trans (congrArg Shape.j e)⟩

def deleted (w:Word) (s:Messages) (Δ:Finset K) (F:Row 3):=
  unpaid w s Δ {component F}

theorem bounds_at (h:Regular F) (hb:0 < b) (hj:2 ≤ j)
    (db:deg (rowMap F) = b) (dj:idx (rowMap F) = j) :
    let V:=plane hb (by omega:0 < j)
    (b:ℝ) * (min b j:ℕ) ≤ term F V ∧ term F V ≤ lowerSize b j:=by
  subst b j
  exact regular_four h hb hj

/-- Combined lower bound at the original Solve13 slope, in the
normalization of the pair budget. The upper bound is its polar price. -/
theorem contribution (hm:Messages6979 w Γ s) (sub:Δ ⊆ Γ) (ne:Δ.Nonempty)
    (hp:Point Γ s R) (rep:Proof05.Represents g (liftLower F))
    (dvd:g ∣ Part21.generic R) (box:InBox (shape4 g) ⟨358,155,48⟩)
    (hb:0 < (shape4 g).b) (hj:2 ≤ (shape4 g).j)
    (here: ∀ a ∈ Δ,atJet F (extend (s a)) = 0)
    (reg: ∀ a ∈ Δ,atJet (pderiv 2 F) (extend (s a)) ≠ 0) :
    let b:= (shape4 g).b
    let j:= (shape4 g).j
    let V:=plane hb (by omega:0 < j)
    max ((b:ℝ) * (min b j:ℕ)) (((deleted w s Δ F).card:ℝ) / lowerRate b j)
        ≤ term F V ∧ term F V ≤ lowerSize b j:=by
  obtain ⟨a,ha⟩:=ne
  obtain ⟨db,dj⟩:=physical_degrees rep
  have d:F.totalDegree ≤ 358:=by
    rw [deg,Proof04.rowMap_wt,MvPolynomial.weightedTotalDegree_one] at db
    exact db.le.trans box.1
  have h:=regular_of_lift rep.irr d (reg a ha)
  have light:=Solve13.lower_weight hp rep dvd (here a ha) (reg a ha)
  have cost:=h.unpaid_le (hm.mono sub) hb box.1 hj box.2.1 db dj rep.irr light here reg
  have price:0 < lowerRate (shape4 g).b (shape4 g).j:=
    lt_of_lt_of_le (by norm_num) (Crit02.rate_lower hb box.1 _).1
  have bounds:=bounds_at h hb hj db dj
  dsimp only at bounds ⊢
  refine ⟨max_le bounds.1 ((div_le_iff₀ price).mpr ?_),bounds.2⟩
  rw [mul_comm]
  exact cost

/-- This version includes the empty regular locus. Its deletion set
and its surface are explicit, so the list bound is one. -/
theorem singleton (hm:Messages6979 w Γ s) (sub:Δ ⊆ Γ)
    (hp:Point Γ s R) (rep:Proof05.Represents g (liftLower F))
    (dvd:g ∣ Part21.generic R) (box:InBox (shape4 g) ⟨358,155,48⟩)
    (hb:0 < (shape4 g).b) (hj:2 ≤ (shape4 g).j)
    (here: ∀ a ∈ Δ,atJet F (extend (s a)) = 0)
    (reg: ∀ a ∈ Δ,atJet (pderiv 2 F) (extend (s a)) ≠ 0) :
    ((deleted w s Δ F).card:ℝ) ≤ max 0
      (lowerRate (shape4 g).b (shape4 g).j * lowerSize (shape4 g).b (shape4 g).j) ∧
    ∀ a ∈ Δ,a ∉ deleted w s Δ F →
      Join03.Branch w (component F) ∧ Join03.Witness s a (component F) ∧
        Solve13.allow w s a (component F):=by
  constructor
  · rcases Δ.eq_empty_or_nonempty with empty | ne
    · simp [empty,deleted,unpaid]
    have price:0 < lowerRate (shape4 g).b (shape4 g).j:=
      lt_of_lt_of_le (by norm_num) (Crit02.rate_lower hb box.1 _).1
    obtain ⟨lo,hi⟩:=contribution hm sub ne hp rep dvd box hb hj here reg
    have e:= (div_le_iff₀ price).mp ((le_max_right _ _).trans (lo.trans hi))
    exact le_max_of_le_right (e.trans_eq (mul_comm _ _))
  intro a ha out
  obtain ⟨P,hP,branch,witness,allow⟩:=Solve13.local_assignment
    (T:= {component F}) ha out
  rw [mem_singleton.mp hP] at branch witness allow
  exact ⟨branch,witness,allow⟩


end
end Koala6979.Link24
