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

def vBoost:Shape:= ⟨621036475957734912000,3473110605799250380800,28528229308916275200⟩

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

def rootF:Shape:= ⟨141,61,18⟩
def tFa:Shape:= ⟨7163232505033175040,76529319753260052480,238279600146166963200⟩
theorem fFa:Front rootF vFull tFa 90 2 59:=
  (Front.join 30
    (Front.join 16
    (Front.join 9
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 45
    (front (by unfold Three; decide +kernel))
    (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))))
theorem gFa:Back rootF tFa 140 2 30:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 13
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 23
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 27
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tFb:Shape:= ⟨7163232505033175040,33749188350987233280,101704510575363271680⟩
theorem fFb:Front rootF vFull tFb 140 2 59:=
  (Front.join 30
    (front (by unfold Three; decide +kernel))
    (Front.join 45
    (front (by unfold Three; decide +kernel))
    (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))))
theorem gFb:Back rootF tFb 50 2 30:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 13
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 23
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 27
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))

theorem checkF (ha:Ray a):PairCheck rootF vFull a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootF 141 61 z ≤ dot vFull z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 141 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fFa gFa hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fFb gFb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

def rootD:Shape:= ⟨144,57,17⟩
def tDa:Shape:= ⟨6446967820480750934,78143534252490009600,243293693753941862400⟩
theorem fDa:Front rootD vDiv tDa 90 2 55:=
  (Front.join 28
    (Front.join 15
    (Front.join 8
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 22
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 42
    (front (by unfold Three; decide +kernel))
    (Front.join 49
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gDa:Back rootD tDa 143 2 28:=
  (Back.join 15
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 22
    (Back.join 19
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 21
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 25
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 27
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tDb:Shape:= ⟨6446967820480750934,34097381628645307734,102829135937763584000⟩
theorem fDb:Front rootD vDiv tDb 143 2 55:=
  (Front.join 28
    (front (by unfold Three; decide +kernel))
    (Front.join 42
    (front (by unfold Three; decide +kernel))
    (Front.join 49
    (front (by unfold Three; decide +kernel))
    (Front.join 52
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))))
theorem gDb:Back rootD tDb 53 2 28:=
  (Back.join 15
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 22
    (Back.join 19
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 25
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 27
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))

theorem checkD (ha:Ray a):PairCheck rootD vDiv a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootD 144 57 z ≤ dot vDiv z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 144 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fDa gDa hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fDb gDb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

def rootB:Shape:= ⟨132,51,17⟩
def tBa:Shape:= ⟨5730710763630451200,71672140641515904000,223237319322842265600⟩
theorem fBa:Front rootB vBoost tBa 90 2 49:=
  (Front.join 25
    (Front.join 13
    (Front.join 7
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 37
    (front (by unfold Three; decide +kernel))
    (Front.join 43
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gBa:Back rootB tBa 131 2 25:=
  (Back.join 13
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 10
    (Back.join 9
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 19
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (Back.join 18
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 22
    (Back.join 21
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tBb:Shape:= ⟨5730710763630451200,27317180300172787200,82465090000488057600⟩
theorem fBb:Front rootB vBoost tBb 131 2 49:=
  (Front.join 25
    (front (by unfold Three; decide +kernel))
    (Front.join 37
    (front (by unfold Three; decide +kernel))
    (Front.join 43
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gBb:Back rootB tBb 41 2 25:=
  (Back.join 13
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 19
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 22
    (Back.join 21
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))

theorem checkB (ha:Ray a):PairCheck rootB vBoost a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootB 132 51 z ≤ dot vBoost z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 132 at hb
  change x.j + y.j ≤ 51 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fBa gBa hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fBb gBb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

end Packs
open Packs in
theorem boosted_pack:Packing ⟨132,51,17⟩ vBoost:=
  ⟨checkB (Or.inl rfl),checkB (Or.inr (Or.inl rfl)),checkB (Or.inr (Or.inr rfl))⟩


open Packs in
theorem full_pack:Packing ⟨141,61,18⟩ vFull:=
  ⟨checkF (Or.inl rfl),checkF (Or.inr (Or.inl rfl)),checkF (Or.inr (Or.inr rfl))⟩

open Packs in
theorem divided_pack:Packing ⟨144,57,17⟩ vDiv:=
  ⟨checkD (Or.inl rfl),checkD (Or.inr (Or.inl rfl)),checkD (Or.inr (Or.inr rfl))⟩

end
end Koala6979.Solve12
