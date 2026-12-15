import ProximityPrize.SubmissionLower.Solve12Mono
import ProximityPrize.SubmissionLower.Proof07Companion

/-!
Packing the chart costs. Isolate a largest index. The other charts have
index at most half the whole index, and their total degrees are smaller
if the isolated chart has large degree. All estimates use the three rays
of the equation chamber separately.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Koala6979.Solve12
noncomputable section
open K1_13 (Shape InBox)
open Part41 (chart bank)
open Proof07 (Eligible coverBox coverChart item dot Packing PairCheck)
open Proof07.Retained (vFull vDiv)
open Proof08 (naturalCost naturalCost_eq)
open Koala6978.Jet4.Subcase2bCore (B_A)

namespace Packs

def Ray (a:Shape):Prop:=a = ⟨1,0,0⟩ ∨ a = ⟨1,1,0⟩ ∨ a = ⟨3,3,1⟩

def Three (P:Shape → Prop):=P ⟨1,0,0⟩ ∧ P ⟨1,1,0⟩ ∧ P ⟨3,3,1⟩

theorem Three.atRay {P:Shape → Prop} (h:Three P) {a:Shape} (ha:Ray a):P a:=by
  rcases ha with rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem Ray.ok {a:Shape} (ha:Ray a):Ok a:=by
  rcases ha with rfl | rfl | rfl <;> exact ⟨by decide,by decide⟩

def bound (r:Shape) (b j:ℕ) (a:Shape):=
  max (naturalCost (chart ⟨b+1,j+1,1⟩) a bank)
    (naturalCost (chart ⟨b,j,min r.t (j/3)⟩) a bank)

variable {r x y a v t:Shape} {b i j k u w l:ℕ}

theorem below (hx:Eligible r x) (hb:x.b ≤ b) (hj:x.j ≤ j) (ha:Ray a) :
    item r x a ≤ bound r b j a:=by
  have hv:Valid (coverChart r x):=Proof07.cover_valid hx
  have hbk:Ok bank:= ⟨by decide,by decide⟩
  unfold bound
  rw [← naturalCost_eq,← naturalCost_eq]
  by_cases ht:x.t = 0
  · refine le_trans ?_ (le_max_left _ _)
    refine price_mono hv (chart_valid (s:= ⟨b+1,j+1,1⟩) le_rfl) ha.ok hbk
      (chart_mono (s:=coverBox r x) ?_)
    simp only [coverBox,if_pos ht,Part41.lowerBox,InBox]
    exact ⟨Nat.succ_le_succ hb,Nat.succ_le_succ hj,le_rfl⟩
  · refine le_trans ?_ (le_max_right _ _)
    have hm:1 ≤ min r.t (j/3):=by
      have:=hx.1.2.2
      have:=hx.2.2.2.1
      omega
    refine price_mono hv (chart_valid (s:= ⟨b,j,min r.t (j/3)⟩) hm) ha.ok hbk
      (chart_mono (s:=coverBox r x) ?_)
    simp only [coverBox,if_neg ht,InBox]
    exact ⟨hb,hj,min_le_min le_rfl (Nat.div_le_div_right hj)⟩

def rate (t a:Shape):=if a.t = 1 then t.t else if a.j = 1 then t.j else t.b

/-- In a range of indices we can use a fixed upper bound on each
of the three costs, or on each cost divided by index. -/
def Front (r v t:Shape) (b i j:ℕ):Prop:=
  ∀ x,Eligible r x → x.b ≤ b → i ≤ x.j → x.j ≤ j → ∀ a,Ray a →
    item r x a + (r.j-x.j)*rate t a ≤ dot v a

def Back (r t:Shape) (b i j:ℕ):Prop:=
  ∀ x,Eligible r x → x.b ≤ b → i ≤ x.j → x.j ≤ j → ∀ a,Ray a →
    item r x a ≤ x.j*rate t a

theorem front (test:Three (fun a => bound r b j a + (r.j-i)*rate t a ≤ dot v a)) :
    Front r v t b i j:=by
  intro x hx hb hi hj a ha
  exact (Nat.add_le_add (below hx hb hj ha)
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hi r.j))).trans (test.atRay ha)

theorem back (test:Three (fun a => bound r b j a ≤ i*rate t a)) :
    Back r t b i j:=by
  intro x hx hb hi hj a ha
  exact (below hx hb hj ha).trans
    ((test.atRay ha).trans (Nat.mul_le_mul_right _ hi))

theorem Front.join (k:ℕ) (h:Front r v t b i k) (g:Front r v t b (k+1) j) :
    Front r v t b i j:=by
  intro x hx hb hi hj
  rcases le_or_gt x.j k with hl | hl
  · exact h x hx hb hi hl
  · exact g x hx hb hl hj

theorem Back.join (k:ℕ) (h:Back r t b i k) (g:Back r t b (k+1) j) :
    Back r t b i j:=by
  intro x hx hb hi hj
  rcases le_or_gt x.j k with hl | hl
  · exact h x hx hb hi hl
  · exact g x hx hb hl hj

theorem pair (h:Front r v t b i j) (g:Back r t u 2 k)
    (hx:Eligible r x) (hy:Eligible r y) (ha:Ray a)
    (hxb:x.b ≤ b) (hxi:i ≤ x.j) (hxj:x.j ≤ j)
    (hyb:y.b ≤ u) (hyj:y.j ≤ k) :
    (r.j-x.j)*item r y a ≤ y.j*(dot v a-item r x a):=by
  have h₁:=h x hx hxb hxi hxj a ha
  have h₂:=g y hy hyb hy.2.2.1 hyj a ha
  calc
    _ ≤ (r.j-x.j)*(y.j*rate t a):=Nat.mul_le_mul_left _ h₂
    _ = y.j*((r.j-x.j)*rate t a):=mul_left_comm _ _ _
    _ ≤ _:=Nat.mul_le_mul_left _ (by omega)

def rootF:Shape:= ⟨129,56,17⟩
def rootD:Shape:= ⟨128,49,15⟩

def tFa:Shape:= ⟨6446967820480750934,70054292238772377600,218223225715067366400⟩
theorem fFa:Front rootF vFull tFa 90 2 54:=
  (Front.join 29
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (Front.join 17
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 41
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gFa:Back rootF tFa 128 2 28:=
  (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 20
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))

def tFb:Shape:= ⟨8514652781061277013,35606805332740707669,111615107326646718464⟩
theorem fFb:Front rootF vFull tFb 128 2 54:=
  (Front.join 44
    (Front.join 29
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gFb:Back rootF tFb 38 2 28:=
  (Back.join 11
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))

theorem checkF (ha:Ray a):PairCheck rootF vFull a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootF 129 56 z ≤ dot vFull z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 129 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fFa gFa hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fFb gFb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

def tDal:Shape:= ⟨5730710763630451200,69515009437857868800,216551861179142400000⟩
theorem fDal:Front rootD vDiv tDal 90 2 43:=
  (Front.join 17
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (Front.join 11
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 26
    (front (by unfold Three; decide +kernel))
    (Front.join 35
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gDal:Back rootD tDal 127 2 24:=
  (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 20
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))

def tDah:Shape:= ⟨979771007352268800,69515009437857868800,216551861179142400000⟩
theorem fDah:Front rootD vDiv tDah 90 44 47:=
  (front (by unfold Three; decide +kernel))
theorem gDah:Back rootD tDah 127 2 5:=
  (back (by unfold Three; decide +kernel))

def tDbl:Shape:= ⟨7720924457940998154,36989972375824284891,112281564831375939840⟩
theorem fDbl:Front rootD vDiv tDbl 127 2 43:=
  (Front.join 26
    (front (by unfold Three; decide +kernel))
    (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gDbl:Back rootD tDbl 37 2 24:=
  (Back.join 11
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))

def tDbh:Shape:= ⟨979771007352268800,20979557355552076800,66129052945895424000⟩
theorem fDbh:Front rootD vDiv tDbh 127 44 47:=
  (front (by unfold Three; decide +kernel))
theorem gDbh:Back rootD tDbh 37 2 5:=
  (back (by unfold Three; decide +kernel))

theorem checkD (ha:Ray a):PairCheck rootD vDiv a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootD 128 49 z ≤ dot vDiv z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 128 at hb
  change x.j + y.j ≤ 49 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases h' :x.j ≤ 43
    · exact pair fDal gDal hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fDah gDah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases h' :x.j ≤ 43
    · exact pair fDbl gDbl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fDbh gDbh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

end Packs

open Packs in
theorem full_pack:Packing ⟨129,56,17⟩ vFull:=
  ⟨checkF (Or.inl rfl),checkF (Or.inr (Or.inl rfl)),checkF (Or.inr (Or.inr rfl))⟩

open Packs in
theorem divided_pack:Packing ⟨128,49,15⟩ vDiv:=
  ⟨checkD (Or.inl rfl),checkD (Or.inr (Or.inl rfl)),checkD (Or.inr (Or.inr rfl))⟩

end
end Koala6979.Solve12
