import ProximityPrize.SubmissionLower.GapChart7117
import ProximityPrize.SubmissionLower.FlexPanel7117
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1900000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed
open Atlas71.Physical
open Atlas71.Lift
open Koala6971.Order2 (Source2)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift nodeL)
open K1_13 (OrderAt)
open Koala7054.Contact (specialize mixed)
open Module Finset
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K}
variable {a h τ C : ℕ} {w : K} {U : Submodule L Source2}
variable {A₀ B₀ : ℕ}
open Atlas71.Crop Atlas71.Crop.Diag Koala7000.Plucker

private theorem elevated (A₀ B₀ : ℕ)
    (agree : ∀ z ∈ t, 178305 ≤ (marks r (g z)).card)
    (hdegAll : ∀ z ∈ t, (g z).natDegree ≤ 131071+(2*h-h))
    {Dpole : PoleData h} (Crt : CRTLift Dpole)
    (hnode : ∀ j i, (Dpole.block j).eval (nodeL i) ≠ 0)
    (hres : ∀ z ∈ t, K1_14_1.MarkResidues Dpole (z-w) (g z))
    {s q : ℕ} (data : Strip.Pack Dpole s)
    (hsplit : ∀ i, SplitAt (Dpole.block i) C q)
    (hsize : 178305+2*(h-s)+2 ≤ 131071+(2*h-h)+τ)
    (hstop : 131071+(2*h-h)+τ < K1.p)
    (hcap : C ≤ τ) (hlower : 6 ≤ 2*h)
    {S D W P : ℕ} (fit : Fits S D W P h) (hsplitC : 2*h ≤ C) :
    ∃ nh U, Donor D W (altitude S D W nh) A₀ B₀ g w t (2*nh-h) τ C C (principal S D W P A₀ B₀ h) U := by
  let nh := h
  have hd : nh ≤ h := le_rfl
  have hh : h ≤ 2*nh := by unfold nh;omega
  have hshift : 131071+(2*nh-h)-2*nh = 131071+h-2*h := by omega
  obtain ⟨m₀⟩ := (hsplit 0).motion
  obtain ⟨m₁⟩ := (hsplit 1).motion
  let word : I → L := fun i => algebraMap K L (r i)
  have low := fit.low
  have hi := (altitude_le S D W hd).trans fit.high
  refine ⟨nh,impose Crt word S D W 0 0,low.trans hsplitC,le_rfl,hcap,hi,?_,?_⟩
  · have hk := fit.stop
    have hp : nh < K1.p := by change nh < 2130706433; omega
    have hr := Diag.physical_rank_up (by omega : 0 < nh) hp Dpole Crt word S 178305 (131071+(2*nh-h))
      D W 0 0 A₀ B₀ P fit.width fit.diameter fit.size
        (by rw [hshift]; exact fit.start) (by omega)
    rw [hshift] at hr
    refine le_trans ?_ hr
    unfold principal
    exact add_le_add (mul_le_mul_of_nonneg_left (balance_trim hd hh S 178305 D W A₀ B₀)
      (by decide : (0:ℤ) ≤ 36)) le_rfl
  intro i ih P hP z hz u v m hm
  have hdeg : (liftPoly (g z)).natDegree ≤ 131071+(2*nh-h) := by
    rw [liftPoly,Polynomial.natDegree_map]
    exact hdegAll z hz
  have hit : ∀ j ∈ marks r (g z), (liftPoly (g z)).eval (nodeL j) = word j := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    dsimp only [liftPoly,nodeL,word]
    rw [Polynomial.eval_map_apply,hj']
  obtain ⟨ha,⟨hp,h₀⟩,h₁⟩ := hP
  exact Strip.order_motion data m₀ m₁ ha (by omega) (by omega) hp hdeg (marks r (g z)) (agree z hz)
    hit (hres z hz) hnode h₀ h₁ (by decide) hsize hstop (low.trans hsplitC) hcap (ih.trans_le hi)
    (Nat.sub_add_cancel ih.le).le (by rw [mul_add,← add_assoc]; exact hm)



private theorem extend {c d b : ℕ} {H : Polynomial L} (hs : SplitAt H c b) (h : c ≤ d) :
    SplitAt H d b := by
  obtain ⟨R,M,S,h₀,h₁,h₂,h₃,h₄,h₅⟩ := hs
  exact ⟨R,M,S,h₀,h₁,h₂.trans h,h₃,h₄,h₅⟩

namespace Numeric

/-- Keep the actual seed price for the common lift while using the larger
space of displacements for the high-degree panel. -/
theorem gap7117 (c : Chord r g t B V F a w) (hn : 264940000000000000 = t.card)
    (agree : ∀ z ∈ t, 178305 ≤ (marks r (g z)).card)
    (eq : h = B.natDegree+a) (low : a+1032 ≤ B.natDegree) (hl : 1032 ≤ h) (hu : h ≤ 1033) :
    ∃ m ≤ h, (∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47236+h ≤ τ+2*m → HasMixedLift g w t h τ C) ∧
      (766 ≤ m → m ≤ 806 → ∀ p : Flex.Panel, p.Ready → p.matches h 806 →
        ∃ nh U, p.Works g w t h (Flex.bill h 806) nh U) := by
  have ha : a = 0 := by omega
  obtain ⟨D,⟨crt⟩,nodes,res,s,hs,⟨data⟩,split⟩ :=
    Strip.charts (h:=h) c (by omega) (by omega) ha
  have hdeg (z) (hz : z ∈ t) : (g z).natDegree ≤ 131071+(2*h-h) := by
    have := c.degree z hz
    omega
  refine ⟨2*s-h,by omega,?_,?_⟩
  · intro C τ hC hc ht
    exact ⟨by omega,hc,h,le_rfl,by omega,by omega,hdeg,D,⟨crt⟩,nodes,res,
       h-(2*s-h),by omega,fun i => extend (split i) hC⟩
  intro h₁ h₂ p ok hh
  obtain ⟨hp,hq,_,hr⟩ := hh
  have fit := Flex.Panel.fits ok hp hq
  rw [ok.data.1,ok.data.2.1] at fit
  have hc : 2*h+806 ≤ p.cost h := by unfold Flex.Panel.cost;omega
  have he : p.cost h ≤ Flex.bill h 806 := by unfold Flex.Panel.cost Flex.bill;omega
  exact elevated 3119999 276799 agree hdeg crt nodes res data
    (fun i => extend (split i) (show 2*h+(2*s-h) ≤ p.cost h by omega))
    (by unfold Flex.bill;omega)
    (by change 131071+(2*h-h)+Flex.bill h 806 < 2130706433;unfold Flex.bill;omega) he
    (by omega) fit (by omega)

end Numeric
end Atlas71.Physical.Mixed
end
