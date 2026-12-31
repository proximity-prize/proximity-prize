import ProximityPrize.SubmissionLower.AtlasMinimum
import ProximityPrize.SubmissionLower.EntryNarrowTrail
import ProximityPrize.SubmissionLower.EntryStripLicense
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers Aster71.Factors
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{b u m c:ℕ}{f:Family}{T:Finset K}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
variable{G J:Form k}{B U p d:ℕ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
/-- For index u the least valid uniform projected degree is max B (u+1). -/
def projectedOK(B U p:ℕ):Prop:=
 ∀i:Fin (U+1),let m:=max B (i.val+1);
  mid_projectedCost m i.val (2*(m-1)) (2*i.val-1)≤((p*i.val*1000000000000:ℕ):ℚ)

instance:Decidable (projectedOK B U p):=by unfold projectedOK;dsimp only;infer_instance

/-- Both factors in a nontrivial conjugate pair have at most half of each degree. -/
def pairedOK(B U p:ℕ):Prop:=
 ∀i:Fin (U/2+1),mid_discard (B/2) i.val≤((p*(2*i.val)*1000000000000:ℕ):ℚ)

instance:Decidable (pairedOK B U p):=by unfold pairedOK;infer_instance






set_option maxHeartbeats 26000000 in
theorem narrow_105_40:projectedOK 105 40 155∧pairedOK 105 40 261:=Kq

set_option maxHeartbeats 26000000 in
theorem narrow_145_60:projectedOK 145 60 316∧pairedOK 145 60 853:=Kq

end Aster71.Contact.Entry
end
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000

noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers Aster71.Tests Aster71.Swell
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [CharP k 2130706433] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {ρ : K →+* k}
  {F H G J D : Form k} {b u n m c p q r t A U l d : ℕ} {f : Family} {T : Finset K}
  {D₀ : Polynomial k} {S₀ : Aster71.Banner.Axis k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
open JointSeed.Ordinary
namespace Trail
variable {N P i j l h : ℕ}

def enough (A U p q : ℕ) : Prop :=
  (176 ≤ q ∨ (A ≤ 176 ∧ 105 ≤ q) ∨ (A ≤ 48 ∧ 26 ≤ q)) ∧
  (U ≤ 125 ∨ 1344 ≤ q ∨ (20 ≤ p ∧ 1298 ≤ q) ∨ (55 ≤ p ∧ 1265 ≤ q) ∨
    (80 ≤ p ∧ 1170 ≤ q) ∨ (120 ≤ p ∧ 1075 ≤ q))

instance : Decidable (enough A U p q) := by unfold enough; infer_instance

private def wideBox (l h u low high : ℕ) : Prop :=
  let B := max high (u+1)
  Auto.cheapWall B u (2*(B-1)) (2*u-1) ((l*low+h*u)*1000000000000)

private instance {low high : ℕ} : Decidable (wideBox l h u low high) := by
  unfold wideBox;dsimp only;infer_instance

private def wideWall (p q : ℕ) : Prop :=
  ∀ i : Fin 3, let v := i.val+126
               wideBox p q v 0 218 ∧ wideBox p q v 219 266 ∧
               wideBox p q v 267 285 ∧ wideBox p q v 286 291 ∧
               wideBox p q v 292 292

private instance : Decidable (wideWall p q) := by unfold wideWall;dsimp only;infer_instance

private theorem wallSound {m u i j z : ℕ} (h : Auto.cheapWall m u i j z) :
    mid_projectedCost m u i j ≤ (z:ℚ) := by
  unfold Auto.cheapWall at h
  have hc : 7729500000*(2*(m:ℚ)*j^2+4*u*j*i) ≤
      4*(z:ℚ)+7729500000*(3*u*j^2) := by exact_mod_cast h
  unfold mid_projectedCost mid_planeFee
  push_cast
  linarith only [hc]

private def lowWall (b q : ℕ) : Prop :=
  ∀ i : Fin 15, wideBox 0 q i.val 0 b

private instance : Decidable (lowWall b q) := by unfold lowWall; infer_instance

private theorem wrapHigh (hp : l ≤ p) (hq : h ≤ q) (hb : b ≤ 292)
    (hu : 126 ≤ u) (hv : u ≤ 128) (hs : wideWall l h) :
    ∃ m : ℕ, b ≤ m ∧ u+1 ≤ m ∧ m ≤ 593 ∧
    mid_projectedCost m u (2*(m-1)) (2*u-1) ≤ (↑((p*b+q*u)*1000000000000:ℕ):ℚ) := by
  have hz := hs ⟨u-126, by omega⟩
  dsimp only at hz
  rw [Nat.sub_add_cancel hu] at hz
  obtain ⟨h1,h2,h3,h4,h5⟩ := hz
  obtain ⟨low,high,hl,hr,hb',hw⟩ : ∃ low high : ℕ, low ≤ b ∧ b ≤ high ∧ high ≤ 292 ∧
      wideBox l h u low high := by
    by_cases i : b ≤ 218
    · exact ⟨0,218,by omega,i,by decide,h1⟩
    by_cases j : b ≤ 266
    · exact ⟨219,266,by omega,j,by decide,h2⟩
    by_cases k : b ≤ 285
    · exact ⟨267,285,by omega,k,by decide,h3⟩
    by_cases v : b ≤ 291
    · exact ⟨286,291,by omega,v,by decide,h4⟩
    exact ⟨292,292,by omega,hb,by decide,h5⟩
  let v := 2*u-1
  let B := max high (u+1)
  let s := 2*(B-1)
  refine ⟨B,hr.trans (le_max_left ..),le_max_right ..,by unfold B;omega,?_⟩
  unfold wideBox at hw
  exact (wallSound hw).trans (Nat.cast_le.mpr
    (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul hp hl) (Nat.mul_le_mul_right _ hq))))

private theorem light (a : Selected k f jets T G H A U p q)
    (g : MidConcrete k f jets) (hi : 3 ∉ (toE H).vars)
    (hb : H.totalDegree ≤ b) (hh : b ≤ 292) (hv : Raw.index H ≤ 14)
    (hq : l ≤ q) (hs : lowWall b l) : False := by
  have he := a.projected g hi (max b (Raw.index H+1)) (hb.trans (le_max_left ..))
    (le_max_right ..) (by omega)
  have hy := wallSound (hs ⟨Raw.index H,by omega⟩)
  dsimp only at hy
  rw [Nat.zero_mul,Nat.zero_add] at hy
  exact he.not_ge (hy.trans (Nat.cast_le.mpr
    (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ hq).trans (Nat.le_add_left ..)))))

private theorem activeBounds (a : Selected k f jets T G H A U p q)
    (g : MidConcrete k f jets) (hi : 3 ∉ (toE H).vars)
    (hA : A ≤ 292) (hU : U ≤ 128) (hs : enough A U p q) :
    15 ≤ Raw.index H ∧ Raw.index H ≤ 125 := by
  have hb := a.degree.trans hA
  have hw := a.weight.trans hU
  constructor
  · by_contra! hl
    rcases hs.1 with h | ⟨ha,h⟩ | ⟨ha,h⟩
    · exact light a g hi hb le_rfl (by omega) h Kq
    · exact light a g hi (a.degree.trans ha) (by decide) (by omega) h Kq
    exact light a g hi (a.degree.trans ha) (by decide) (by omega) h Kq
  by_contra! hu
  have step : ¬ ∃ m : ℕ, H.totalDegree ≤ m ∧ Raw.index H+1 ≤ m ∧ m ≤ 593 ∧
      mid_projectedCost m (Raw.index H) (2*(m-1)) (2*Raw.index H-1) ≤
        (↑((p*H.totalDegree+q*Raw.index H)*1000000000000:ℕ):ℚ) := by
    rintro ⟨m,hm,hu',hm',hp⟩
    exact (a.projected g hi m hm hu' hm').not_ge hp
  apply step
  rcases hs.2 with h | h | ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩
  · exact False.elim (hu.not_ge (a.weight.trans h))
  · exact wrapHigh (Nat.zero_le _) h hb hu hw Kq
  · exact wrapHigh x y hb hu hw Kq
  · exact wrapHigh x y hb hu hw Kq
  · exact wrapHigh x y hb hu hw Kq
  exact wrapHigh x y hb hu hw Kq

variable {g : MidConcrete k f (fieldJet E ρ f)} {σ : ℚ}

theorem low (a : Selected k f jets (Raw.rest f jets D) G H A U p q)
    (w : Bundle (k:=k) (E:=E) g D σ)
    (hr : r ≤ D.totalDegree) (ht : t ≤ Raw.index D)
    (hz : σ*1000000 ≤ (↑(1000000-P:ℕ))*midLongSum)
    (hA : A ≤ 292) (hU : U ≤ 128) (hs : enough A U p q)
    (hc : Auto.StripLicense A U r t P p q 15) :
    3 ∈ (toE H).vars ∧ Raw.index H ≤ 14 := by
  have hD : ∀ x ∈ locus jets (Raw.rest f jets D) H, eval (jets x) (toE D) ≠ 0 :=
    fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).2
  have hpay := a.pay
  unfold mixture at hpay
  have hn : (p*H.totalDegree+q*Raw.index H)*1000000000000 <
      (locus jets (Raw.rest f jets D) H).card := by omega
  by_cases hi : 3 ∈ (toE H).vars
  · refine ⟨hi,?_⟩
    by_contra! h
    exact hc.deny w (a.ready hA hU hi) a.degree (j:=0) a.weight h (by decide)
      hr ht hD hz hn (fun hj => (hj rfl).elim)
  obtain ⟨hl,hu⟩ := activeBounds a g hi hA hU hs
  obtain ⟨R,u',hw,hh,hR⟩ := Incidence.activate_ready g a.inc a.box (a.degree.trans hA) hu a.positive hi
  have eq : u'-(u'-Raw.index H) = Raw.index H := by omega
  exfalso
  refine hc.deny w hR a.degree (j:=u'-Raw.index H) (by rw [eq];exact a.weight)
    (by omega) (by omega) hr ht hD hz (by rw [eq];exact hn) ?_
  unfold Auto.ActiveLimit
  rw [eq]
  exact fun _ => a.projected g hi

end Trail
end Aster71.Contact.Entry
end
