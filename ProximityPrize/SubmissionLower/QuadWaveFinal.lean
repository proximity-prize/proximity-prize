import ProximityPrize.SubmissionLower.QuadWaveCoveSum
import ProximityPrize.SubmissionLower.QuadLoomFluxMatch
import ProximityPrize.SubmissionLower.QuadWaveFine
import ProximityPrize.SubmissionLower.QuadJetAccount
import ProximityPrize.SubmissionLower.QuadShoreJetDuneScope
import ProximityPrize.SubmissionLower.TwinJetJoin17
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Jet.Radius.Repeat
open Finset Dune
open scoped Classical
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000
section
def mass (d:ℕ) := sharpSlope d*100000
structure Rate where
  r : ℕ
  w : ℕ
  p : ℕ
  g : ℕ
  x : ℕ
  q : ℕ
  j : ℕ
  m : ℕ
  h : ℕ
  z : ℕ
  u : ℕ

namespace Rate

def cost (s:Rate) (b g u t z x:ℕ) :=
  s.r+s.g*(disc g+t)+s.x*disc x+s.j*(disc (g-u)+t)+s.m*flag b g t+s.h*x+s.z*z+s.u*u

def Check (s:Rate) (d a b f l g u t z x p y:ℕ) : Prop :=
  let k:=mass d-y*s.q
  let n:=g+u+x+p+z+y
  let m:=s.cost b g u t z x
  let h:=m+s.p*fuel a (g+u) t p
  k*n≤h ∧ k*(n+2)≤h+s.w ∧
  (t=1 → k*(n+1)≤h ∧ (0<y → y<l → k*(n+1)+s.q*(2*(l-y))≤h)) ∧
  (t=0 → (2≤p → p<a → k*(n+1)≤ m+s.p*(p*(p+1)+1)) ∧
    (0<x → x<f →
      k*(n+1)≤h+s.x+(if p=a then min s.x (s.p*p) else 0) ∧
      (0<y → y<l → k*(n+1)+s.q*(2*(l-y))≤h+s.x)))

instance (s:Rate) (d a b f l g u t z x p y:ℕ) :
    Decidable (s.Check d a b f l g u t z x p y) := by
  unfold Check;dsimp only;infer_instance


def Good (s:Rate) (d a b c f e l:ℕ) : Prop :=
  mass d≤ s.w ∧ 2*a*s.p≤ s.w ∧ 2*(b-1)*s.g+2*s.j+s.m≤ s.w ∧
  2*(f-1)*s.x+s.h≤ s.w ∧ s.z≤ s.w ∧ s.u≤ s.w+2*s.j ∧ d*s.q≤ s.w ∧
  l*s.q+s.w≤10000000 ∧ l*s.q≤ mass d ∧ (s.j=0 ∨ (b=3 ∧ c=1)) ∧
  s.r*262144+(s.m+f*s.h+e*s.z+c*s.u)*83839+
    (a*a*s.p+disc b*s.g+disc f*s.x+d*l*s.q+2*s.j+s.m+f*s.h+e*s.z+c*s.u+
      (d-(a+b+c+f+e+l+1))*s.w)*132162+sharpFee d*100000≤d*132162*10000000 ∧
  ∀g:Fin (b+1),∀u:Fin (c+1),∀t:Fin 2,(t.val=1→0<g.val ∧ g.val<b) →
    ∀z:Fin (e+1),∀x:Fin (f+1),∀p:Fin (a+1),∀y:Fin (l+1),s.Check d a b f l g u t z x p y

instance (s:Rate) (d a b c f e l:ℕ) : Decidable (s.Good d a b c f e l) := by unfold Good;infer_instance
end Rate

def Valid (d:ℕ) (T:ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→Rate) : Prop :=
  ∀a:Fin (d-4),3≤a.val→∀b:Fin 5,2≤b.val→∀c:Fin 4,1≤c.val→
  4≤b.val+c.val→b.val+c.val≤5→
  ∀f:Fin (d-a.val-b.val-c.val),∀e:Fin (d-a.val-b.val-c.val-f.val),
  ∀l:Fin (d-a.val-b.val-c.val-f.val-e.val),
  (b.val+c.val=5 → a.val=6) → (a.val≤4 → 3≤f.val) →
    (T a b c f e l).Good d a b c f e l

instance (d:ℕ) (T:ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→Rate) : Decidable (Valid d T) := by unfold Valid;infer_instance

end
section
def table10 : ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→Rate
  | 5,3,1,0,0,0=>⟨19714302,10000000,857142,0,0,0,2571428,857142,0,0,11142857⟩
  | 5,2,2,0,0,0=>⟨18857158,10000000,857142,2571428,0,0,0,857142,0,0,6000000⟩
  | _,_,_,_,_,_=>⟨0,0,0,0,0,0,0,0,0,0,0⟩

theorem valid10 : Valid 10 table10 :=Kq

def table11 : ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→Rate
  | 3,3,1,3,0,0=>⟨25500000,10000000,1200000,0,1500000,0,3000000,0,0,0,11700000⟩
  | 3,2,2,3,0,0=>⟨24750000,10000000,1500000,1500000,1500000,0,0,2250000,0,0,5250000⟩
  | 5,3,1,0,0,0=>⟨19909105,8181818,818181,0,0,0,3000000,0,0,0,12000000⟩
  | 5,2,2,0,0,0=>⟨18857160,8571428,857142,2571428,0,0,0,857142,0,0,6000000⟩
  | 5,3,1,0,0,1=>⟨22857163,8952380,761904,0,0,666666,2285714,761904,0,0,9904761⟩
  | 5,3,1,0,1,0=>⟨19714302,10000000,857142,0,0,0,2571428,857142,0,6000000,11142857⟩
  | 5,3,1,1,0,0=>⟨19714302,10000000,857142,0,0,0,2571428,857142,6000000,0,11142857⟩
  | 5,2,2,0,0,1=>⟨22095258,8952380,761904,2285714,0,666666,0,761904,0,0,5333333⟩
  | 5,2,2,0,1,0=>⟨18857158,10000000,857142,2571428,0,0,0,857142,0,6000000,6000000⟩
  | 5,2,2,1,0,0=>⟨18857158,10000000,857142,2571428,0,0,0,857142,6000000,0,6000000⟩
  | 6,3,1,0,0,0=>⟨22666686,10000000,666666,0,0,0,2666666,666666,0,0,11333333⟩
  | 6,2,2,0,0,0=>⟨22000018,10000000,666666,2666666,0,0,0,666666,0,0,6000000⟩
  | _,_,_,_,_,_=>⟨0,0,0,0,0,0,0,0,0,0,0⟩

theorem valid11 : Valid 11 table11 :=Kq

def table12 : ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→Rate
  | 6,4,1,0,0,0=>⟨26833350,10000000,666666,1500000,0,0,0,0,0,0,6000000⟩
  | 6,3,2,0,0,0=>⟨26222242,10000000,666666,888888,0,0,0,2444444,0,0,6000000⟩
  | 6,2,3,0,0,0=>⟨22000018,10000000,666666,2666666,0,0,0,666666,0,0,6000000⟩
  | 3,3,1,3,0,0=>⟨24681822,8181818,1363636,0,1500000,0,3000000,0,0,0,11863636⟩
  | 3,2,2,3,0,0=>⟨24750003,8205882,1367647,2955882,1500000,0,0,0,0,0,5911764⟩
  | 3,3,1,3,0,1=>⟨26583340,9000000,1250000,0,1500000,666666,2750000,0,0,0,10666666⟩
  | 3,3,1,3,1,0=>⟨25500000,10000000,1200000,0,1500000,0,3000000,0,0,6000000,11700000⟩
  | 3,3,1,4,0,0=>⟨25500000,10000000,1200000,0,1500000,0,3000000,0,0,0,11700000⟩
  | 3,2,2,3,0,1=>⟨25750008,9000000,1500000,1500000,1500000,666666,0,1916666,0,0,4916666⟩
  | 3,2,2,3,1,0=>⟨24750000,10000000,1500000,1500000,1500000,0,0,2250000,0,6000000,5250000⟩
  | 3,2,2,4,0,0=>⟨24750000,10000000,1500000,1500000,1500000,0,0,2250000,0,0,5250000⟩
  | 4,3,1,3,0,0=>⟨25000000,10000000,1250000,0,1500000,0,3000000,0,0,0,12000000⟩
  | 4,2,2,3,0,0=>⟨25000000,10000000,1250000,3000000,1500000,0,0,0,0,0,6000000⟩
  | 5,3,1,0,0,0=>⟨19909105,8181818,818181,0,0,0,3000000,0,0,0,12000000⟩
  | 5,2,2,0,0,0=>⟨19909105,8181818,818181,3000000,0,0,0,0,0,0,6000000⟩
  | 5,3,1,0,0,1=>⟨22418925,7702702,770270,0,0,608108,3000000,0,0,0,10783783⟩
  | 5,3,1,0,1,0=>⟨19909105,8181818,818181,0,0,0,3000000,0,0,6000000,12000000⟩
  | 5,3,1,1,0,0=>⟨19909105,8181818,818181,0,0,0,3000000,0,6000000,0,12000000⟩
  | 5,2,2,0,0,1=>⟨22371441,7714285,771428,2914285,0,600000,0,171428,0,0,5400000⟩
  | 5,2,2,0,1,0=>⟨18857160,8571428,857142,2571428,0,0,0,857142,0,6000000,6000000⟩
  | 5,2,2,1,0,0=>⟨18857160,8571428,857142,2571428,0,0,0,857142,6000000,0,6000000⟩
  | 5,3,1,0,0,2=>⟨26835190,7252747,725274,0,0,461538,2175824,725274,0,0,9428571⟩
  | 5,3,1,0,1,1=>⟨23142870,8914285,771428,0,0,600000,2314285,771428,0,5400000,10028571⟩
  | 5,3,1,0,2,0=>⟨19714302,10000000,857142,0,0,0,2571428,857142,0,6000000,11142857⟩
  | 5,3,1,1,0,1=>⟨23142870,8914285,771428,0,0,600000,2314285,771428,5400000,0,10028571⟩
  | 5,3,1,1,1,0=>⟨19714302,10000000,857142,0,0,0,2571428,857142,6000000,6000000,11142857⟩
  | 5,3,1,2,0,0=>⟨25714302,10000000,857142,0,3000000,0,2571428,857142,0,0,11142857⟩
  | 5,2,2,0,0,2=>⟨24785720,7857142,785714,1857142,0,500000,0,1285714,0,0,5000000⟩
  | 5,2,2,0,1,1=>⟨22371441,8914285,771428,2314285,0,600000,0,771428,0,5400000,5400000⟩
  | 5,2,2,0,2,0=>⟨18857158,10000000,857142,2571428,0,0,0,857142,0,6000000,6000000⟩
  | 5,2,2,1,0,1=>⟨22371441,8914285,771428,2314285,0,600000,0,771428,5400000,0,5400000⟩
  | 5,2,2,1,1,0=>⟨18857158,10000000,857142,2571428,0,0,0,857142,6000000,6000000,6000000⟩
  | 5,2,2,2,0,0=>⟨24857158,10000000,857142,2571428,3000000,0,0,857142,0,0,6000000⟩
  | 6,3,1,0,0,0=>⟨22090914,8181818,681818,0,0,0,3000000,0,0,0,12000000⟩
  | 6,2,2,0,0,0=>⟨22090914,8181818,681818,3000000,0,0,0,0,0,0,6000000⟩
  | 6,3,1,0,0,1=>⟨24000020,8666666,666666,0,0,666666,2666666,0,0,0,10666666⟩
  | 6,3,1,0,1,0=>⟨22666686,10000000,666666,0,0,0,2666666,666666,0,6000000,11333333⟩
  | 6,3,1,1,0,0=>⟨22666686,10000000,666666,0,0,0,2666666,666666,6000000,0,11333333⟩
  | 6,2,2,0,0,1=>⟨23333354,8666666,666666,2666666,0,666666,0,666666,0,0,5333333⟩
  | 6,2,2,0,1,0=>⟨22000018,10000000,666666,2666666,0,0,0,666666,0,6000000,6000000⟩
  | 6,2,2,1,0,0=>⟨22000018,10000000,666666,2666666,0,0,0,666666,6000000,0,6000000⟩
  | 7,3,1,0,0,0=>⟨22666686,10000000,666666,0,0,0,2666666,666666,0,0,11333333⟩
  | 7,2,2,0,0,0=>⟨23400000,10000000,600000,2400000,0,0,0,1200000,0,0,6000000⟩
  | _,_,_,_,_,_=>⟨0,0,0,0,0,0,0,0,0,0,0⟩

theorem valid12 : Valid 12 table12 :=Kq


theorem choose_rate {d a b c f e l:ℕ} (hd:d≤12) (ha:3≤a) (hb:2≤b) (hc:1≤c)
    (hv:4≤b+c) (hw:b+c≤5) (hs:a+b+c+f+e+l+1≤d)
    (h₅:b+c=5 → a=6) (h₄:a≤4 → 3≤f) : ∃s:Rate,s.Good d a b c f e l := by
  have hr:∃T,Valid d T:=by
    have hd₀:10≤d:=by omega
    interval_cases d
    · exact ⟨_,valid10⟩
    · exact ⟨_,valid11⟩
    · exact ⟨_,valid12⟩
  obtain ⟨T,hT⟩:=hr
  exact ⟨_,hT ⟨a,by omega⟩ ha ⟨b,by omega⟩ hb ⟨c,by omega⟩ hc hv hw
    ⟨f,by simp;omega⟩ ⟨e,by simp;omega⟩ ⟨l,by simp;omega⟩ h₅ h₄⟩

end
section
structure Local (a b c f e l v w g u t x p z y W F Q:ℕ) : Prop where
  hg : g≤b
  hu : u≤c
  trace : t=1 → 0<g ∧ g<b
  pt : Dune.Point a (b+c) f e l v w (g+u) t x p z y W F Q

variable {s:Rate} {d a b c u f e l v w g t x p z y W F Q k n:ℕ}

private theorem pay_extra (h₀:fuel a g t p≤W) (h₁:1≤F)
    (h₂:p=a → 2≤F ∨ fuel a g t p+p≤W) (s:Rate) :
    s.p*fuel a g t p+s.x+(if p=a then min s.x (s.p*p) else 0)≤ s.p*W+s.x*F := by
  have h₃:=Nat.mul_le_mul_left s.p h₀
  have h₄:=Nat.mul_le_mul_left s.x h₁
  rw [mul_one] at h₄
  by_cases hp:p=a
  · rw [if_pos hp]
    rcases h₂ hp with h|h
    · have h₅:=Nat.mul_le_mul_left s.x h
      omega
    have h₅:=Nat.mul_le_mul_left s.p h
    rw [mul_add] at h₅
    omega
  rw [if_neg hp]
  omega

private theorem pay_vertical (h₀:v≤n+w+1) (hk:k≤ s.w) (hw:1≤w) :
    k*v+s.w≤k*(n+2)+s.w*w := by
  obtain ⟨u,hu⟩:=Nat.exists_eq_add_of_le hw
  have h₁:=Nat.mul_le_mul_left k (show v≤n+2+u by omega)
  have h₂:=Nat.mul_le_mul_right u hk
  rw [mul_add] at h₁
  rw [hu,mul_add s.w,mul_one]
  omega

theorem Rate.control (ht:s.Good d a b c f e l) (hh:Local a b c f e l v w g u t x p z y W F Q) :
    mass d*v ≤ s.cost b g u t z x+s.w*w+s.p*W+s.x*F+s.q*Q := by

  have hs:=hh.pt
  obtain ⟨hw,_,_,_,_,_,_,_,hq,_,_,hr⟩:=ht
  specialize hr ⟨g,by have:=hh.hg;omega⟩ ⟨u,by have:=hh.hu;omega⟩
    ⟨t,by have:=hs.ht;omega⟩ hh.trace ⟨z,by have:=hs.hz;omega⟩ ⟨x,by have:=hs.hx;omega⟩
    ⟨p,by have:=hs.hp;omega⟩ ⟨y,by have:=hs.hy;omega⟩
  change s.Check d a b f l g u t z x p y at hr
  obtain ⟨h₀,h₁,h₂,h₃⟩:=hr
  let k:=mass d-y*s.q
  rw [←show k=mass d-y*s.q from rfl] at h₀ h₁ h₂ h₃
  have h₄:y*s.q≤ mass d:=(Nat.mul_le_mul_right s.q hs.hy).trans hq
  have hk:k≤ s.w:=(Nat.sub_le _ _).trans hw
  have h₅:k+y*s.q=mass d:=Nat.sub_add_cancel h₄
  have h₆:=Nat.mul_le_mul_left s.p hs.base
  have h₇:=Nat.mul_le_mul_right w hk
  have h₈:=Nat.mul_le_mul_left k (show v≤g+u+x+p+z+y+1+w by have:=hs.cap;omega)
  rw [mul_add] at h₈
  rw [←h₅,add_mul,mul_comm y s.q,mul_assoc s.q]
  have he:t=1 ∨ t=0:=by have:=hs.ht;omega
  rcases hs.extra with ⟨hz,hv⟩|⟨hv,hy,hl,hz⟩
  · have hm:=Nat.mul_le_mul_left s.q hz
    rcases hv with hv|hv|hv
    · have hn:=Nat.mul_le_mul_left k hv
      rw [mul_add] at hn
      omega
    · have hn:=pay_vertical hs.cap hk hv
      omega
    rcases he with he|he
    · have hn:=(h₂ he).1
      omega
    obtain ⟨ha,hb⟩:=h₃ he
    rcases hv with hv|⟨hm₀,hp,hc⟩|⟨hx,hf,h₉,hc⟩
    · omega
    · specialize ha hm₀ hp
      have hn:=Nat.mul_le_mul_left s.p hc
      omega
    have hn:=pay_extra hs.base h₉ hc s
    have ho:=(hb hx hf).1
    omega
  have hm:=Nat.mul_le_mul_left s.q hz
  rw [mul_add] at hm
  rcases he with he|he
  · have hn:=(h₂ he).2 hy hl
    omega
  obtain ⟨hx,hf,h₉⟩:=hv.resolve_left (by omega)
  have hn:=Nat.mul_le_mul_left s.x h₉
  rw [mul_one] at hn
  have ho:=((h₃ he).2 hx hf).2 hy hl
  omega


end
end
section
variable {s:Rate} {d a b c f e l w W G F Zeta Q J₀ M₀ U₀ V₀ T H R A B L D:ℕ}
local notation "nn" => (132162:ℕ)
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000
theorem Rate.sum_control (ht:s.Good d a b c f e l) (hd:a+b+c+f+e+l+1≤d)
    (hT:d*nn≤T) (hH:a*nn≤H) (hR:b*nn≤R) (hD:c*nn≤D) (hA:f*nn≤A)
    (hB:e*nn≤B) (hL:l*nn≤L) (hE:w+H+R+D+A+B+L+nn≤T)
    (hW:W+a*a*nn≤2*a*H)
    (hG:G+disc b*nn≤2*(b-1)*R)
    (hF:F+disc f*nn≤2*(f-1)*A)
    (hJ:b=3 → c=1 → J₀+2*nn+2*D≤2*R)
    (hM:M₀+b*nn≤R+nn+83839)
    (hU:U₀≤A+f*83839) (hV:V₀≤B+e*83839) (hZ:Zeta≤D+c*83839)
    (hQ:Q+d*l*nn≤l*T+d*L) :
    s.r*262144+s.w*w+s.p*W+s.g*G+s.x*F+s.j*J₀+s.m*M₀+s.h*U₀+s.z*V₀+s.u*Zeta+
      s.q*Q+sharpFee d*100000≤T*10000000 := by
  obtain ⟨_,htp,htg,htx,htz,htu,htq,htw,_,hsj,hcost,_⟩:=ht
  have h₃:s.j*(J₀+2*nn+2*D)≤ s.j*(2*R):=by
    rcases hsj with h|⟨hb,hc⟩
    · simp [h]
    exact Nat.mul_le_mul_left _ (hJ hb hc)
  have h₄:2*s.j*b=4*s.j+2*s.j*c:=by
    rcases hsj with h|⟨hb,hc⟩
    · simp [h]
    rw [hb,hc];ring
  obtain ⟨t₀,ht₀⟩:=Nat.exists_eq_add_of_le hT
  obtain ⟨p₀,hp₀⟩:=Nat.exists_eq_add_of_le hH
  obtain ⟨g₀,hg₀⟩:=Nat.exists_eq_add_of_le hR
  obtain ⟨u₀,hu₀⟩:=Nat.exists_eq_add_of_le hD
  obtain ⟨x₀,hx₀⟩:=Nat.exists_eq_add_of_le hA
  obtain ⟨z₀,hz₀⟩:=Nat.exists_eq_add_of_le hB
  obtain ⟨l₀,hl₀⟩:=Nat.exists_eq_add_of_le hL
  have hc:=congrArg (fun r:ℕ=>r*s.w*nn) (Nat.sub_add_cancel hd)
  subst T H R D A B L
  unfold disc at hcost hG hF
  linarith only [hcost,hc,h₃,h₄,
    Nat.mul_le_mul_left s.p hW,Nat.mul_le_mul_left s.g hG,Nat.mul_le_mul_left s.x hF,
    Nat.mul_le_mul_left s.u hZ,Nat.mul_le_mul_left s.q hQ,Nat.mul_le_mul_left s.m hM,
    Nat.mul_le_mul_left s.h hU,Nat.mul_le_mul_left s.z hV,Nat.mul_le_mul_left s.w hE,
    Nat.mul_le_mul_right p₀ htp,Nat.mul_le_mul_right g₀ htg,Nat.mul_le_mul_right x₀ htx,
    Nat.mul_le_mul_right z₀ htz,Nat.mul_le_mul_right u₀ htu,Nat.mul_le_mul_right l₀ htq,
    Nat.mul_le_mul_right t₀ htw]

end
section
variable {d a b c f e l T H R D A B L:ℕ}
local notation "nn" => (132162:ℕ)
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000
theorem exclude {ι:Type} {I:Finset ι} {w g u t x p z y v W F Q:ι→ℕ}
    (hi:I.card≤262144) (hd:d≤12) (ha:3≤a) (hb:2≤b) (hc:1≤c)
    (hv₀:4≤b+c) (hw₀:b+c≤5) (hs:a+b+c+f+e+l+1≤d)
    (h₅:b+c=5 → a=6) (h₄:a≤4 → 3≤f)
    (hT:d*nn≤T) (hH:a*nn≤H) (hR:b*nn≤R) (hD:c*nn≤D) (hA:f*nn≤A)
    (hB:e*nn≤B) (hL:l*nn≤L) (hE:(∑i∈I,w i)+H+R+D+A+B+L+nn≤T)
    (hW:(∑i∈I,W i)+a*a*nn≤2*a*H)
    (hG:(∑i∈I,(disc (g i)+t i))+disc b*nn≤2*(b-1)*R)
    (hF:(∑i∈I,(disc (x i)+F i))+disc f*nn≤2*(f-1)*A)
    (hJ:b=3 → c=1 → (∑i∈I,(disc (g i-u i)+t i))+2*nn+2*D≤2*R)
    (hM:(∑i∈I,flag b (g i) (t i))+b*nn≤R+nn+83839)
    (hU:(∑i∈I,x i)≤A+f*83839)
    (hV:(∑i∈I,z i)≤B+e*83839)
    (hZ:(∑i∈I,u i)≤D+c*83839)
    (hQ:(∑i∈I,Q i)+d*l*nn≤l*T+d*L)
    (hv:100*T< sharpSlope d*(∑i∈I,v i)+sharpFee d)
    (hp:∀i∈I,Local a b c f e l (v i) (w i) (g i) (u i) (t i) (x i) (p i) (z i) (y i)
      (W i) (F i) (Q i)) : False := by
  obtain ⟨s,h⟩:=choose_rate hd ha hb hc hv₀ hw₀ hs h₅ h₄
  have ht:=Rate.sum_control h hs hT hH hR hD hA hB hL hE hW hG hF hJ hM hU hV hZ hQ
  have hj:=sum_le_sum (s:=I) (fun i hi=> Rate.control h (hp i hi))
  simp only [Rate.cost,sum_add_distrib,←Finset.mul_sum,sum_const,smul_eq_mul] at hj
  simp only [sum_add_distrib] at ht
  rw [mul_add s.x] at ht
  have hh:=Nat.mul_le_mul_left s.r hi
  rw [mul_comm s.r I.card] at hh
  rw [mass,mul_comm (sharpSlope d) 100000,mul_assoc 100000] at hj
  omega

end
end Aster71.Plane.Jet.Radius.Repeat
end
noncomputable section
namespace Aster71.Plane.Jet.Radius
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open Cramer (Frozen incl)
open Koala29.Contact.Syl
open scoped Classical
variable {k:Type} [Field k] [Infinite k] [CharP k 2130706433]
variable {P Q F G M N W:Aster71.Plane.Cramer.Poly k} {d m n p q i:ℕ}
local notation "em" => Cramer.embed k
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
local notation "px" => Polynomial.X
local notation "pc" => Polynomial.C
local notation "xc" => Polynomial.C Polynomial.X
variable {A B U V D J K R Ybase Zeta H:Four k} {a r:k}
open Panel
variable {L O T₀:Four k}
variable {D₁:Four k}
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
structure Grain (N:Aster71.Plane.Cramer.Poly k) (O Ybase A Zeta B T₀ D₁:Four k) : Prop where
  eq : N=em Ybase*em (O*A)*em (Zeta*B)
  nY : Ybase≠0
  nA : A≠0
  nB : B≠0
  nZ : Zeta≠0
  xY : degreeOf 1 Ybase=0
  fY : Fixed Ybase
  fA : Fixed A
  fB : Fixed B
  fZ : Fixed Zeta
  ha : Horizontal A
  hz : Horizontal (Zeta*B)
  sa : Squarefree (T₀*A)
  ab : ∃i:ℕ,D₁*(Zeta*B)∣(T₀*A)^i
  zv : ∃T:Four k,T₀=Zeta*T ∧ IsRelPrime B T
  split : O=T₀*D₁
  support : ∃i:ℕ,D₁∣T₀^i

theorem RoughStream.grain (s:RoughStream G N J U V L R O) :
    ∃Ybase A Zeta B T₀ D₁:Four k,Grain N O Ybase A Zeta B T₀ D₁ := by
  obtain ⟨T₀,j,hT₀,⟨D₁,hD₁⟩,hj⟩:=exists_squarefree_dvd_pow_of_ne_zero s.nO
  have hn₀:T₀*D₁≠0:=hD₁ ▸ s.nO
  have hd₁:D₁∣T₀^j:=(show D₁∣O by rw [hD₁];exact dvd_mul_left ..).trans hj
  obtain ⟨Ybase,X₀,D,H,h⟩:=axis_pillar s.nN s.fN
  have hv:IsRelPrime (em O) (em Ybase):=axis_horizontal s.hO s.fO (axis_em_ne h.nY)
    ((panel_y _).trans h.xY)
  have ho:O∣X₀*(D*H):=by
    have he:=s.dO
    rw [h.eq,mul_assoc,←map_mul] at he
    have ht:=map_dvd (Cramer.forward k) (hv.dvd_of_dvd_mul_left he)
    rw [Cramer.forward_embed,Cramer.forward_embed,Polynomial.C_dvd_iff_dvd_coeff] at ht
    simpa only [Polynomial.coeff_C_zero] using ht 0
  obtain ⟨i,hi⟩:=h.ab

  have ht:T₀∣X₀*(D*H):=(show T₀∣O from ⟨D₁,hD₁⟩).trans ho
  have hd:T₀∣X₀:=(hT₀.dvd_pow_iff_dvd (Nat.succ_ne_zero i)).mp
    (ht.trans (by rw [pow_succ'];exact mul_dvd_mul_left _ hi))
  obtain ⟨A,hA⟩:=hd
  have hn:T₀*A≠0:=hA ▸ h.nA
  have hta:Squarefree (T₀*A):=hA ▸ h.sa
  have hda:IsRelPrime D₁ A:=(squarefree_mul_iff.mp hta).1.pow_left.of_dvd_left hd₁
  rw [hD₁,hA,mul_assoc,mul_dvd_mul_iff_left hT₀.ne_zero] at ho
  obtain ⟨W,hW⟩:=hda.dvd_of_dvd_mul_left ho
  letI : GCDMonoid (Four k) := UniqueFactorizationMonoid.toGCDMonoid _
  obtain ⟨B,T,hB,hT,hc⟩:=_root_.extract_gcd W T₀
  let Zeta:=GCDMonoid.gcd W T₀
  change W=Zeta*B at hB
  change T₀=Zeta*T at hT
  rw [hB] at hW
  have hn':D₁*(Zeta*B)≠0:=hW ▸ mul_ne_zero h.nB h.nZ
  have hnb:=right_ne_zero_of_mul hn'
  have hzb:Zeta*B∣D*H:=by rw [hW];exact dvd_mul_left ..
  have hf:=(h.fB.mul h.fZ).factor (mul_ne_zero h.nB h.nZ) hzb
  have hag:A∣X₀:=by rw [hA];exact dvd_mul_left ..
  refine ⟨Ybase,A,Zeta,B,T₀,D₁,h.eq.trans ?_,h.nY,right_ne_zero_of_mul hn,
    right_ne_zero_of_mul hnb,left_ne_zero_of_mul hnb,h.xY,h.fY,
    h.fA.factor h.nA hag,hf.factor hnb (dvd_mul_left ..),hf.factor hnb (dvd_mul_right ..),
    h.ha.part hag,h.hz.part hzb,hta,⟨i,by rw [←hA,←hW];exact hi⟩,⟨T,hT,?_⟩,hD₁,⟨j,hd₁⟩⟩
  · rw [hA,hW,hD₁];simp only [map_mul];ring
  exact fun _ h₁ h₂=>isUnit_of_dvd_unit (dvd_gcd h₁ h₂) hc

end
section
variable (h:Grain N O Ybase A Zeta B T₀ D₁)
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
include h

theorem Grain.rad (ho:O≠0) : T₀≠0 ∧ D₁≠0 ∧ T₀∣O ∧ D₁∣O := by
  have hh:T₀*D₁≠0:=h.split ▸ ho
  exact ⟨left_ne_zero_of_mul hh,right_ne_zero_of_mul hh,⟨_,h.split⟩,⟨_,h.split.trans (mul_comm ..)⟩⟩

theorem Grain.proper (ho:O≠0) (hh:Jet.Radius.Horizontal O)
    (he:¬Squarefree O) (hs:¬∀a r:k,∃j:ℕ,Sharp (Cubic.Grid.Arc.spot a r O) j) :
    2≤degreeOf 1 T₀ ∧ 1≤degreeOf 1 D₁ := by
  obtain ⟨hn,hD,ht,hd⟩:=h.rad ho
  constructor
  · by_contra! hc
    apply hs
    obtain ⟨i,hi⟩:=h.support
    apply hh.linear ho
    intro P hp hv
    have hq:P∣T₀^(i+1):=hv.trans (by rw [h.split,pow_succ'];exact mul_dvd_mul_left _ hi)
    exact (small_factor (hp.dvd_of_dvd_pow hq) hn 1).trans (by omega)
  by_contra! hn'
  have hu:=hh D₁ (by omega) hd
  apply he
  rw [h.split]
  exact fun d hq=>h.sa.of_mul_left d (hq.trans (by
    exact mul_dvd_mul_left _ hu.dvd |>.trans (by rw [mul_one])))

theorem Grain.div (ho:O≠0) (hh:Jet.Radius.Horizontal O) (hc:degreeOf 1 D₁=1) : D₁∣T₀ := by
  obtain ⟨hn,hD,ht,hd⟩:=h.rad ho
  have hs:Squarefree D₁:=by
    intro d hq
    have hdd:=small_factor hq hD 1
    have hnd:=left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero hD hq)
    rw [degreeOf_mul_eq hnd hnd] at hdd
    exact hh _ (by omega) ((dvd_mul_right ..).trans (hq.trans hd))
  obtain ⟨i,hi⟩:=h.support
  exact hs.isRadical i T₀ hi

theorem Grain.same (ho:O≠0) (a r:k) : roughFlag a r O=roughFlag a r T₀ := by
  obtain ⟨hn,hD,ht,hd⟩:=h.rad ho
  have he:Sharp (Cubic.Grid.Arc.spot a r O) (axisOrdAt a r O) ↔ Sharp (Cubic.Grid.Arc.spot a r T₀) (axisOrdAt a r T₀):=by
    constructor
    · exact fun hs=>sharp_part (axis_probe a r hn) hs (map_dvd _ ht)
    intro hs
    obtain ⟨i,hi⟩:=h.support
    have hq:=map_dvd (Cubic.Grid.Arc.spot a r) hi
    rw [map_pow] at hq
    have hv:=sharp_part (axis_probe a r hD) (hs.pow i) hq
    rw [h.split,map_mul,axis_probe_mul _ _ hn hD]
    exact hs.mul hv
  simp only [roughFlag,he]

end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
def ThreePart (O L:Four k) : Prop :=
  ∃D:Four k,degreeOf 1 D=3 ∧ D∣L ∧ IsRelPrime O D ∧
    ∀E:Four k,E^2∣D→degreeOf 1 E=0

theorem repeat_base {J₀:Aster71.Plane.Cramer.Poly k}
    (h:Partition N M G P Q J₀) (hd:degreeOf 0 J₀=3)
    (hc:IsRelPrime (em O) M) : ThreePart O (rate M 0) := by
  have hs:=h.upper
  have hl:em (rate J₀ 0)∣M:=by rw [←hs.zero_part];exact h.split
  refine ⟨rate J₀ 0,hs.pieces.2.trans hd,hs.rate_div h.split 0,?_,?_⟩
  · intro X₀ hx hy
    have ht:=hc (map_dvd (em) hx) ((map_dvd (em) hy).trans hl)
    have hu:=ht.map (Cramer.forward k)
    rw [Cramer.forward_embed] at hu
    simpa using hu.map (Polynomial.evalRingHom (0:Four k))
  intro E he
  have hm:=map_dvd (em) he
  rw [map_pow,pow_two,←hs.zero_part] at hm
  have hi:=degree_dvd (show em E∣1 from (h.distinct _ hm).dvd) one_ne_zero 0
  rw [panel_y] at hi
  simpa using hi

theorem Grain.three (h:Grain N O Ybase A Zeta B T₀ D₁) (s:RoughStream G N J U V L R O)
    (hL:ThreePart O L) : 3≤degreeOf 1 A := by
  obtain ⟨D,h₀,h₁,h₂,h₃⟩:=hL
  have hdn:=ne_zero_of_dvd_ne_zero s.nL h₁
  obtain ⟨E,W,hE,hh,hw⟩:=horizontal_part hdn
  have hn:E*W≠0:=hE ▸ hdn
  have hd:E∣D:=⟨W,hE⟩
  have hs:Squarefree E:=by
    intro T ht
    exact hh T (h₃ T (by rw [pow_two];exact ht.trans hd)) ((dvd_mul_right ..).trans ht)
  rw [hE,degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),hw,add_zero] at h₀
  have hf:=s.fL.factor s.nL (hd.trans h₁)
  obtain ⟨i,hi⟩:=s.gone
  have hN:em E∣N:=hh.power hs s.fN (one_ne_zero (α:=Polynomial k)) (n:=i)
    (by rw [map_one,mul_one];exact (map_dvd _ (hd.trans h₁)).trans hi)
  have hv:IsRelPrime (em E) (em Ybase):=axis_horizontal hh hf (axis_em_ne h.nY)
    ((panel_y _).trans h.xY)
  rw [h.eq,mul_assoc,←map_mul] at hN
  have ht:=map_dvd (Cramer.forward k) (hv.dvd_of_dvd_mul_left hN)
  rw [Cramer.forward_embed,Cramer.forward_embed,Polynomial.C_dvd_iff_dvd_coeff] at ht
  have hg:E∣O*A*(Zeta*B):=by simpa only [Polynomial.coeff_C_zero] using ht 0
  obtain ⟨j,hj⟩:=h.ab
  have hq:E∣(T₀*A)^(j+1):=by
    rw [pow_succ']
    refine hg.trans ?_
    rw [h.split,show T₀*D₁*A*(Zeta*B)=T₀*A*(D₁*(Zeta*B)) by ring]
    exact mul_dvd_mul_left _ hj
  have hc:IsRelPrime E T₀:=((h₂.of_dvd_right hd).of_dvd_left ⟨_,h.split⟩).symm
  have hy:=hc.dvd_of_dvd_mul_left (hs.isRadical (j+1) (T₀*A) hq)
  exact h₀.symm.trans_le (small_factor hy h.nA 1)

end
end Aster71.Plane.Jet.Radius
end
noncomputable section
namespace Aster71.Plane.Jet.Radius.Cove
open Finset
section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000
section
def table10b4 : ℕ→ℕ→ℕ→ℕ→Row
  | 5,0,0,0=>⟨2457857152,1000000000,88571428,155000000,0,0,0,0,0,0,0,0,0,0,0⟩
  | _,_,_,_=>⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩

theorem valid10b4 : Valid 10 4 table10b4 :=Kq

end
section
def table11b4 : ℕ→ℕ→ℕ→ℕ→Row
  | 3,3,0,0=>⟨2776119413,1000000000,62686567,143283582,71641791,0,0,8955223,0,0,0,0,143283582,0,0⟩
  | 5,0,0,0=>⟨2596153865,807692307,80769230,103846153,0,0,0,0,0,184615384,0,0,0,0,0⟩
  | 5,0,0,1=>⟨2647619059,800000000,76190476,133333333,0,0,66666666,0,0,0,0,0,0,0,0⟩
  | 5,0,1,0=>⟨2728378400,1000000000,64864864,150000000,0,0,0,0,0,0,0,0,0,145945945,0⟩
  | 5,1,0,0=>⟨2728571440,1000000000,85714285,100000000,0,0,0,200000000,0,0,0,0,0,0,0⟩
  | 6,0,0,0=>⟨2683333350,1000000000,66666666,150000000,0,0,0,0,0,0,0,0,0,0,0⟩
  | _,_,_,_=>⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩

theorem valid11b4 : Valid 11 4 table11b4 :=Kq

end
section
def table12b4 : ℕ→ℕ→ℕ→ℕ→Row
  | 3,3,0,0=>⟨3060000000,720000000,120000000,60000000,60000000,0,0,120000000,0,0,0,0,0,0,0⟩
  | 3,3,0,1=>⟨2880000010,800000000,80000000,100000000,50000000,0,66666666,66666666,0,0,0,0,100000000,0,0⟩
  | 3,3,1,0=>⟨3131632669,1000000000,52040816,107142857,55102040,0,0,0,42857142,0,0,0,113265306,156122448,153061224⟩
  | 3,4,0,0=>⟨2914285741,1000000000,85714285,85714285,42857142,0,0,85714285,0,0,0,0,85714285,0,0⟩
  | 4,0,0,3=>⟨3040714320,754285714,94285714,117857142,0,0,42857142,0,0,0,0,0,0,0,0⟩
  | 4,0,1,2=>⟨2960227280,775000000,70454545,112500000,0,0,50000000,0,25000000,0,0,0,0,197727272,0⟩
  | 4,0,2,1=>⟨2943000000,864000000,108000000,135000000,0,270000000,60000000,0,0,0,0,0,0,0,0⟩
  | 4,0,3,0=>⟨2880000000,1000000000,120000000,150000000,0,130000000,0,0,0,0,0,0,0,0,0⟩
  | 4,1,0,2=>⟨3070329688,749450549,72527472,120879120,0,0,46153846,24175824,0,0,0,0,145054945,0,0⟩
  | 4,1,1,1=>⟨2927777793,800000000,59259259,83333333,0,0,66666666,0,66666666,0,0,0,118518518,185185185,244444444⟩
  | 4,1,2,0=>⟨3028571446,1000000000,85714285,142857142,0,300000000,0,28571428,0,0,0,0,171428571,0,0⟩
  | 4,2,0,1=>⟨2877777796,800000000,66666666,122222222,66666666,0,66666666,22222222,0,0,0,0,133333333,0,0⟩
  | 4,2,1,0=>⟨3037500000,1000000000,56250000,150000000,93750000,0,0,0,0,0,0,0,103125000,126562500,117187500⟩
  | 4,3,0,0=>⟨3096296316,1000000000,66666666,103703703,37037037,0,0,61728395,0,0,0,0,88888888,0,0⟩
  | 5,0,0,0=>⟨2884615393,692307692,69230769,115384615,0,0,0,0,0,0,0,0,0,0,0⟩
  | 5,0,0,1=>⟨2719148950,765957446,76595744,114893617,0,0,63829787,0,0,76595744,0,0,0,0,0⟩
  | 5,0,0,2=>⟨3028021996,761538461,72527472,126923076,0,0,46153846,0,0,0,0,0,0,0,0⟩
  | 5,0,1,0=>⟨2898387107,774193548,58064516,87096774,0,0,0,0,62903225,0,0,0,0,193548387,0⟩
  | 5,0,1,1=>⟨2868518534,800000000,59259259,98148148,0,0,66666666,0,51851851,0,0,0,0,185185185,0⟩
  | 5,0,2,0=>⟨2978571440,1000000000,85714285,150000000,0,300000000,0,0,0,0,0,0,0,0,0⟩
  | 5,1,0,0=>⟨2840000021,800000000,66666666,115555555,0,0,0,22222222,0,84444444,0,0,133333333,0,0⟩
  | 5,1,0,1=>⟨2842063506,828571428,76190476,105555555,0,0,66666666,111111111,0,0,0,0,66666666,0,0⟩
  | 5,1,1,0=>⟨3283333357,1000000000,66666666,16666666,0,0,0,0,133333333,0,0,0,0,133333333,600000000⟩
  | 5,2,0,0=>⟨3075000000,1000000000,75000000,75000000,0,0,0,150000000,0,0,0,0,37500000,0,0⟩
  | 6,0,0,0=>⟨2826666688,800000000,66666666,106666666,0,0,0,0,0,160000000,0,0,0,0,0⟩
  | 6,0,0,1=>⟨2800000019,800000000,66666666,133333333,0,0,66666666,0,0,0,0,0,0,0,0⟩
  | 6,0,1,0=>⟨2728378400,1000000000,64864864,150000000,0,0,0,0,0,0,0,0,0,145945945,0⟩
  | 6,1,0,0=>⟨3033333350,1000000000,66666666,100000000,0,0,0,200000000,0,0,0,0,0,0,0⟩
  | 7,0,0,0=>⟨2683333350,1000000000,66666666,150000000,0,0,0,0,0,0,0,0,0,0,0⟩
  | _,_,_,_=>⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩

theorem valid12b4 : Valid 12 4 table12b4 :=Kq

end
section
def table12b5 : ℕ→ℕ→ℕ→ℕ→Row
  | 6,0,0,0=>⟨3033333350,1000000000,66666666,100000000,0,0,0,0,0,0,0,0,0,0,0⟩
  | _,_,_,_=>⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩

theorem valid12b5 : Valid 12 5 table12b5 :=Kq

end
end
section
open Dune
open scoped Classical
section
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000
theorem choose_row {d a b f e l:ℕ} (hd:d≤12) (ha:2≤a) (hb:4≤b) (hc:b≤5) (he:e≤b)
    (hv:b+2≤2*a) (hs:a+b+f+e+l+1≤d) (hu:a≤b→b+2≤2*(f+e+l)) (hf:a=3→b=4→3≤f) :
    ∃s:Row,s.Good d a b f e l := by
  have ht:∃T,Valid d b T:=by
    have hd₀:10≤d:=by omega
    interval_cases d <;> interval_cases b
    · exact ⟨_,valid10b4⟩
    · omega
    · exact ⟨_,valid11b4⟩
    · omega
    · exact ⟨_,valid12b4⟩
    · exact ⟨_,valid12b5⟩
  obtain ⟨T,hT⟩:=ht
  exact ⟨_,hT ⟨a,by omega⟩ ha hv ⟨f,by simp;omega⟩
    ⟨e,by simp;omega⟩ ⟨l,by simp;omega⟩ hu hf⟩

end
section
variable {d a b f e l T H R A B L:ℕ}
local notation "nn" => (132162:ℕ)
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000
theorem exclude {ι:Type} {I:Finset ι} {w g t x p z y v W F Q:ι→ℕ}
    (hi:I.card≤262144) (hd:d≤12) (ha:2≤a) (hb:4≤b) (hc:b≤5) (he:e≤b)
    (ho:b+2≤2*a) (hs:a+b+f+e+l+1≤d) (hu:a≤b→b+2≤2*(f+e+l)) (hf:a=3→b=4→3≤f)
    (hT:d*nn≤T) (hH:a*nn≤H) (hR:b*nn≤R) (hA:f*nn≤A)
    (hB:e*nn≤B) (hL:l*nn≤L) (hE:(∑i∈I,w i)+H+R+A+B+L+nn≤T)
    (hW:(∑i∈I,W i)+a*a*nn≤2*a*H)
    (hG:(∑i∈I,(disc (g i)+t i))+disc b*nn≤2*(b-1)*R)
    (hF:(∑i∈I,(disc (x i)+F i))+disc f*nn≤2*(f-1)*A)
    (hZ:(∑i∈I,(disc (z i)+signal b e (t i)))+disc e*nn≤2*(e-1)*B)
    (hC:(∑i∈I,g i*x i)+b*f*nn≤f*R+b*A)
    (hJ:e=1 → (∑i∈I,(disc (g i-z i)+t i))+disc (b-e)*nn+2*(b-e-1)*B≤2*(b-e-1)*R)
    (hM:(∑i∈I,flag b (g i) (t i))+b*nn≤R+nn+83839)
    (hU:f=1 → (∑i∈I,x i)≤A+83839)
    (hV:e=1 → (∑i∈I,z i)≤B+83839)
    (hIP:(∑i∈I,p i*x i)+a*f*nn≤f*H+a*A)
    (hIZ:(∑i∈I,p i*z i)+a*e*nn≤e*H+a*B)
    (hIX:(∑i∈I,x i*z i)+f*e*nn≤e*A+f*B)
    (hQ:(∑i∈I,Q i)+d*l*nn≤l*T+d*L)
    (hv:100*T<duneSlope d*(∑i∈I,v i)+duneFee d)
    (hp:∀i∈I,Point a b f e l (v i) (w i) (g i) (t i) (x i) (p i) (z i) (y i) (W i) (F i) (Q i)) :
    False := by
  obtain ⟨s,h⟩:=choose_row hd ha hb hc he ho hs hu hf
  have ht:=Row.sum_control h hs he hT hH hR hA hB hL hE hW hG hF hZ hC hJ hM hU hV hIP hIZ hIX hQ
  have hj:=sum_le_sum (s:=I) (fun i hi=> Row.control h (hp i hi))
  simp only [Row.cost,sum_add_distrib,←Finset.mul_sum,sum_const,smul_eq_mul] at hj
  simp only [sum_add_distrib,unit] at ht
  rw [mul_add s.x] at ht
  have hh:=Nat.mul_le_mul_left s.r hi
  rw [mul_comm s.r I.card] at hh
  rw [flux,mul_comm (duneSlope d) 10000000,mul_assoc 10000000] at hj
  omega

end
end
end Aster71.Plane.Jet.Radius.Cove
end
noncomputable section
namespace Aster71.Plane.Jet.Radius
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open Cramer (Frozen incl)
open Koala29.Contact.Syl
open scoped Classical
variable {k:Type} [Field k] [Infinite k] [CharP k 2130706433]
variable {P Q F G M N W:Aster71.Plane.Cramer.Poly k} {d m n p q i:ℕ}
local notation "em" => Cramer.embed k
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
local notation "px" => Polynomial.X
local notation "pc" => Polynomial.C
local notation "xc" => Polynomial.C Polynomial.X
variable {A B U V D J K R Ybase Zeta H:Four k} {a r:k}
open Panel
variable {L O T₀:Four k}
section
variable {ι:Type} {I:Finset ι} {site value:ι→k}
variable {g:k→Polynomial k} {S T:k→k} {Γ:Finset k}
variable {D₀ D₁ D₂:Aster71.Plane.Cramer.Poly k}
local notation "ma" => Cramer.altitude 132162
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
theorem rough_stream (h:Scene Γ g S T I site value F)
    (p:Projected Γ g S T F P Q G (weightedTotalDegree Cramer.total F) 2)
    (hd:7≤weightedTotalDegree Cramer.total F) (hf:weightedTotalDegree Cramer.total F≤16)
    (hh:weightedTotalDegree heat G=2) (ht:degreeOf 3 G=2)
    (hk:Tag.Pure K) (hJ:Fixed J) (hU:Fixed U) (hV:Fixed V) (hr:IsRelPrime U V)
    (h₁:rate F 1=K*(J*U)) (h₂:rate F 2=K*(J*V)) (h₃:em (Aster71.Plane.Jet.Radius.axis (rate F 0) K)=em L*em R)
    (hη:η G=N*em R) (hk':em R∣kick G) (hb:Balance (em (J*V)) (em L*em R) G)
    (hN:Solid N) (hL:Fixed L) (hR:degreeOf 2 R=0) (hR₁:2≤degreeOf 1 R)
    (hc:Aster71.Plane.Jet.Radius.Cleared (em R)) (hp:Partition N (em L) (lin (em (J*U)) (em (J*V))) D₀ D₁ D₂)
    (hx:∃D:Four k,Fixed D ∧ D≠0 ∧ invariant U V D (L*R))

    (hInv:invariant U V R (pderiv 3 R))
    (hStem:∃H:Four k,H≠0 ∧ stem R=V*H) (how:degreeOf 1 V+2≤2*degreeOf 1 R)
    (hO:Fixed O) (hON:O≠0) (hOH:Radius.Horizontal O) (hOD:em O∣N)
    (hparts:∃P:Four k,V=O*P ∧ degreeOf 1 P=0)
    (hlow:2≤degreeOf 1 O) (hhigh:degreeOf 1 O≤5)
    (hcredit:degreeOf 1 R=degreeOf 1 O → 3*degreeOf 1 O+2≤2*degreeOf 0 N) :
    RoughStream G N J U V L R O := by
  have hA:=hJ.mul hV
  have hB:=hJ.mul hU
  have h₀:=axis_live h hA hB h₁ h₂
  rw [h₃] at h₀
  have nA:=right_ne_zero_of_mul h₀
  have nJV:J*V≠0:=by intro he;exact nA (by rw [he,map_zero])
  have nJ:=left_ne_zero_of_mul nJV
  have nV:=right_ne_zero_of_mul nJV
  have hL':=left_ne_zero_of_mul (left_ne_zero_of_mul h₀)
  have hR':=right_ne_zero_of_mul (left_ne_zero_of_mul h₀)
  have nL:L≠0:=by intro he;exact hL' (by rw [he,map_zero])
  have nR:R≠0:=by intro he;exact hR' (by rw [he,map_zero])
  obtain ⟨nN,_,hcap⟩:=eta_load p.linear hη
  rw [panel_y] at hcap
  have hs:=scene_spun h p hh ht hA hB hk h₁ h₂
  rw [h₃] at hs
  have hD:=scene_drift h p hA hB hk h₁ h₂ (solid_embed hL) hc h₃ hη
  have he:=(hb.support hη hL' hR' hD nA (solid_embed hA) hc (solid_embed hL) hN).1
  obtain ⟨ha,hb',hh',ht''⟩:=axis_income h hd hf hk hA hB h₁ h₂
  rw [h₃,Cramer.altitude_mul hL' hR'] at hh'
  have hl:ma (em L)≤5000000:=by omega
  have hy:degreeOf 0 (em (J*V))<2130706433:=by rw [panel_y];omega

  have hL₀:=measure_own L nL 132162
  have hy':degreeOf 0 (em L)<2130706433:=by rw [panel_y];omega
  have hx':∀i∈(em L).support,((em L).coeff i).natDegree<2130706433 := by
    intro i hi
    have ht:=(term_alt 132162 hi).trans hl
    omega
  obtain ⟨i,hi⟩:=(hp.layers hr nN (solid_embed hL) hL' hy' hx').1
  have hg:=hi.trans (pow_dvd_pow_of_dvd (show D₂∣N from ⟨D₀,hp.left.trans (mul_comm ..)⟩) i)
  exact ⟨hh,hη,hs,hb,hk',hJ,hU,hV,hL,hR,hN,nJ,nV,nL,nR,nN,hR₁,
    scene_width h p hd hf hA hB hk h₁ h₂ (solid_embed hL) hN hc h₃ hη hb,
    hcap,hy,ht'',hl,he,⟨i,hg⟩,hc,hx,hr,hInv,hStem,how,by omega,hO,hON,hOH,hOD,hparts,hlow,hhigh,hcredit⟩


end
section
local notation "nn" => (132162:ℕ)
local notation "ma" => Cramer.altitude 132162
variable {ι:Type} {I:Finset ι} {site value:ι→k}
variable {g:k→Polynomial k} {S T:k→k} {Γ:Finset k}
variable {A₀ B₀ C₀:Aster71.Plane.Cramer.Poly k}
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
section
theorem cove_axis (h:Scene Γ g S T I site value F) (hr:Panel.Ranked F)
    (p:Projected Γ g S T F P Q G (weightedTotalDegree Cramer.total F) 2)
    (hh:weightedTotalDegree heat G=2) (hd:weightedTotalDegree total G≤12)
    (ht:degreeOf 3 G=2)
    (hk:Tag.Pure K) (hj:Fixed J) (hu:Fixed U) (hl:Fixed L) (hR:Fixed R)
    (hRy:degreeOf 1 R=0) (hrp:IsRelPrime U (L*R))
    (hB:rate F 1=K*(L*J*U)) (hD:rate F 2=K*(L*J*(L*R)))
    (hM:em (Aster71.Plane.Jet.Radius.axis (rate F 0) K)=M*W) (hN:η G=N*W)
    (hn:Solid N) (hw:Aster71.Plane.Jet.Radius.Cleared W) (hkick:W∣kick G)
    (hc:Balance (em (L*J*(L*R))) (M*W) G)
    (hH:H≠0) (hStem:stem (rate W 0)=L*R*H)
    (hW:degreeOf 1 H+degreeOf 1 (L*R)+2≤2*degreeOf 0 W)
    (hInv:invariant U (L*R) (rate W 0) (pderiv 3 (rate W 0)))
    (hfm:Fixed (rate M 0)) (hme:M=em (rate M 0)) (hwe:W=em (rate W 0))
    (hw₂:degreeOf 2 (rate W 0)=0)
    (htrans:∃J₀:Four k,Fixed J₀ ∧ J₀≠0 ∧ invariant U (L*R) J₀ (rate M 0*rate W 0))
    (hpart:Partition N M (lin (em (L*J*U)) (em (L*J*(L*R)))) A₀ B₀ C₀)
    (hhz:Radius.Horizontal L) (hsq:Squarefree L) (hbase:em L∣A₀)
    (hb:4≤degreeOf 1 L) (hb':degreeOf 1 L≤5)
    (hcredit:degreeOf 0 W≤degreeOf 1 L → 3*degreeOf 1 L+2≤2*degreeOf 0 N)
    (hrent:degreeOf 0 W=3→degreeOf 1 L=4→∀{Y₁ A Z₁ B:Four k},RoughShell N L Y₁ A Z₁ B→3≤degreeOf 1 A) : False := by
  by_cases ha:degreeOf 0 W≤1
  · exact small_axis_core h hr h.near p hh hd ht hn hN ha
  have he:degreeOf 0 W=degreeOf 1 (rate W 0):=by
    conv_lhs=>rw [hwe,panel_y]
  rw [hme,hwe] at hM hc
  rw [hme] at hpart
  rw [hwe] at hN hkick hw
  have hdiv:em L∣N:=hbase.trans ⟨C₀,hpart.left⟩
  have hx:=rough_stream h p (h.seven hr) h.near hh ht hk (hl.mul hj) hu (hl.mul hR) hrp
    hB hD hM hN hkick hc hn hfm hw₂ (by omega) hw hpart htrans hInv ⟨H,hH,hStem⟩
    (by omega) hl hsq.ne_zero hhz hdiv ⟨R,rfl,hRy⟩ (by omega) hb' (by rw [←he];exact fun h=>hcredit h.le)
  obtain ⟨Ybase,A,Zeta,B,sh⟩:=hx.shell hsq
  obtain ⟨v,hv⟩:=hx.ledger sh h p hd ht
  obtain ⟨hIP,hIZ,hIX⟩:=hx.crosses sh h.sites value
  have hsize:=sh.size hx.nO
  have hu₁:degreeOf 1 (rate W 0)≤degreeOf 1 L→
      degreeOf 1 L+2≤2*(degreeOf 1 A+degreeOf 1 Zeta+degreeOf 1 B):=by
    intro hw
    have :=hcredit (by omega)
    omega
  have hf:degreeOf 1 (rate W 0)=3→degreeOf 1 L=4→3≤degreeOf 1 A:=
    fun h₁ h₂=>hrent (he.trans h₁) h₂ sh
  exact Cove.exclude hv.hi hv.hd hv.ha hb hb' hv.he hv.ho hv.hs hu₁ hf
    hv.hT hv.hH hv.hR hv.hA hv.hB hv.hL hv.hE hv.hW hv.hG hv.hF hv.hZ hv.hC hv.hJ
    hv.hM hv.hU hv.hV hIP hIZ hIX hv.hQ hv.hv hv.hp


end
section
theorem rough_axis (h:Scene Γ g S T I site value F) (hr:Panel.Ranked F)
    (p:Projected Γ g S T F P Q G (weightedTotalDegree Cramer.total F) 2)
    (hh:weightedTotalDegree heat G=2) (hd:weightedTotalDegree total G≤12)
    (ht:degreeOf 3 G=2)
    (hk:Tag.Pure K) (hj:Fixed J) (hu:Fixed U) (hl:Fixed L) (hR:Fixed R)
    (hRy:degreeOf 1 R=0) (hrp:IsRelPrime U (L*R))
    (hB:rate F 1=K*(L*J*U)) (hD:rate F 2=K*(L*J*(L*R)))
    (hM:em (Aster71.Plane.Jet.Radius.axis (rate F 0) K)=M*W) (hN:η G=N*W)
    (hn:Solid N) (hw:Aster71.Plane.Jet.Radius.Cleared W) (hkick:W∣kick G)
    (hc:Balance (em (L*J*(L*R))) (M*W) G)
    (hH:H≠0) (hStem:stem (rate W 0)=L*R*H)
    (hW:degreeOf 1 H+degreeOf 1 (L*R)+2≤2*degreeOf 0 W)
    (hInv:invariant U (L*R) (rate W 0) (pderiv 3 (rate W 0)))
    (hfm:Fixed (rate M 0)) (hme:M=em (rate M 0)) (hwe:W=em (rate W 0))
    (hw₂:degreeOf 2 (rate W 0)=0)
    (htrans:∃J₀:Four k,Fixed J₀ ∧ J₀≠0 ∧ invariant U (L*R) J₀ (rate M 0*rate W 0))
    (hpart:Partition N M (lin (em (L*J*U)) (em (L*J*(L*R)))) A₀ B₀ C₀)
    (hhz:Radius.Horizontal L) (hsq:Squarefree L) (hbase:em L∣A₀)
    (hb:2≤degreeOf 1 L) (hb':degreeOf 1 L≤3)
    (hcredit:degreeOf 0 W=degreeOf 1 L → 3*degreeOf 1 L+2≤2*degreeOf 0 N) : False := by
  by_cases ha:degreeOf 0 W≤1
  · exact small_axis_core h hr h.near p hh hd ht hn hN ha
  have he:degreeOf 0 W=degreeOf 1 (rate W 0):=by
    conv_lhs=>rw [hwe,panel_y]
  rw [hme,hwe] at hM hc
  rw [hme] at hpart
  rw [hwe] at hN hkick hw
  have hdiv:em L∣N:=hbase.trans ⟨C₀,hpart.left⟩
  have hx:=rough_stream h p (h.seven hr) h.near hh ht hk (hl.mul hj) hu (hl.mul hR) hrp
    hB hD hM hN hkick hc hn hfm hw₂ (by omega) hw hpart htrans hInv ⟨H,hH,hStem⟩
    (by omega) hl hsq.ne_zero hhz hdiv ⟨R,rfl,hRy⟩ hb (by omega) (by rwa [←he])
  obtain ⟨Ybase,A,Zeta,B,hb⟩:=hx.shell hsq
  obtain ⟨v,hv⟩:=hx.ledger hb h p hd ht
  exact hv.exclude hb'


end
end
end Aster71.Plane.Jet.Radius
end
noncomputable section
namespace Aster71.Plane.Jet.Prism
set_option backward.isDefEq.respectTransparency true
open MvPolynomial Finset Cubic.Grid.Arc Cubic.Grid.Arc.Tag Sieve QuadTaylor.Euler.Simple Radius Panel
open scoped Classical
variable {k:Type} [Field k] [Infinite k] [CharP k 2130706433]
variable {A B E D U V P Q L M J W K R H N:Four k}
local notation "∇₀" => pderiv (1:Fin 4)
local notation "∂ₛ" => pderiv (2:Fin 4)
local notation "∂ₜ" => pderiv (3:Fin 4)
local notation "τ" => Tag.transport
variable {s t:k} {a d:ℕ}
section
local notation "em" => Cramer.embed k
local notation "η" => pderiv (2:Fin 4)
section
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k} {F G Pₚ Qₚ H₀:Aster71.Plane.Cramer.Poly k} {σ:k→+*k}
set_option maxHeartbeats 1750000
set_option maxRecDepth 15000
theorem horizon_clean {B:Four k}
    (hx:degreeOf 1 M=3) (hy:degreeOf 1 N=3)
    (hb:degreeOf 1 B=4) (hw:axisMinor M N≠0)
    (hg:B∣axisMinor M N) (hm:IsRelPrime B M)
    (D:Four k) (hd:D^2∣M) : degreeOf 1 D=0 := by
  have ht:D∣M:=(dvd_pow_self D (by decide:2≠0)).trans hd
  have hu:D∣∇₀ M:=by
    obtain ⟨R,hR⟩:=hd
    refine ⟨2*∇₀ D*R+D*∇₀ R,?_⟩
    rw [hR,pow_two,pderiv_mul,pderiv_mul];ring
  have hc: D∣axisMinor M N:=dvd_sub (dvd_mul_of_dvd_left ht _)
    (dvd_mul_of_dvd_right hu _)
  have hh: B*D∣axisMinor M N:=(hm.of_dvd_right ht).mul_dvd hg hc
  have hn:=ne_zero_of_dvd_ne_zero hw hh
  have hq:=small_factor hh hw 1
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),hb] at hq
  have :=minor_bound hx.le hy.le hw
  omega

end
section
open Twin
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k} {F G Pₚ Qₚ H₀:Aster71.Plane.Cramer.Poly k} {σ:k→+*k}
set_option maxHeartbeats 1750000
set_option maxRecDepth 15000
namespace Sector
variable (u:Sector Γ g S T I site value F)
variable (v:Sector Γ g T S I site value (Twin.dual F))


include v in
theorem horizon_basis (hx:Aster71.Plane.Jet.Twin.Marked σ Γ g S T)
    (ha₀:degreeOf 0 u.W=3) (hb₀':degreeOf 1 u.L=4) :
    ∃M:Four k, degreeOf 1 M=3 ∧ M∣rate u.M 0 ∧ IsRelPrime u.L M ∧
      ∀D:Four k,D^2∣M → degreeOf 1 D=0 := by
  have ha:degreeOf 0 u.W≤5:=by omega
  have hb:degreeOf 0 u.W≤degreeOf 1 u.L:=by omega
  obtain ⟨hw,_,hm⟩:=u.mirror_sizes v hx
  have h:=u.panel
  have h':=v.panel
  have hs:=u.scene
  have hs':=v.scene
  have hd:=scene_height hs.near
  obtain ⟨c,H,L,R,T₁,hc,hb₀⟩:=h.size h' u.hr v.hr hs.rate_ne (hs.bounds.short 0)
    (hs.bounds.short 2) hs'.rate_ne (hs'.bounds.short 0) (hs'.bounds.short 2) u.hweq.symm
    (v.hweq.symm.trans hw.symm) u.hlarge ha (hb.trans_eq u.vl.symm) hm hd
  obtain ⟨hk,_,hv⟩:=h.slope hs.rate_ne
  obtain ⟨_,hW,_,_,_⟩:=h.width hs.rate_ne u.hr (hs.bounds.short 0) (hs.bounds.short 2)
  obtain ⟨_,hE,_⟩:=h'.width hs'.rate_ne v.hr (hs'.bounds.short 0) (hs'.bounds.short 2)
  have hT:=transfer (h.pivot h' hs.rate_ne).1 (h'.slope hs'.rate_ne).2.2
    (twin_move h'.fix.2.1 h'.fix.2.2.1 h'.move)
  have h₀:=hb₀.no_meet h.pure u.horiz (left_ne_zero_of_mul u.lvn) (dvd_mul_right ..)
    h.fix.2.2.1 hv h.cop (thin_first h.clean hW h.still) (twin_thin (thin_first h'.clean hE h'.still))
    (by omega) h.move hT
  have h₁:=hb₀.content h.pure hk u.horiz (dvd_mul_right ..) h.cop h.move h.live
  have hdL:=h₀.of_dvd_right (dvd_mul_right L R)
  refine ⟨L,hb₀.high.trans ha₀,?_,hdL,horizon_clean (hb₀.high.trans ha₀)
    (hb₀.top.trans ha₀) hb₀' hb₀.active h₁ hdL⟩
  rw [hb₀.lhs]
  exact dvd_mul_left ..

end Sector
end
end
section
variable {Ybase Z₁:Four k}
set_option maxHeartbeats 1750000
set_option maxRecDepth 15000
theorem horizon_cost (hn:M≠0) (hl:degreeOf 1 M≤100)
    (hs:M∣Ybase*(L*A)*(Z₁*B)*∇₀ M) (hh:H∣M) (hc:IsRelPrime L H)
    (ha:∀D:Four k,D^2∣H → degreeOf 1 D=0)
    (hy:Ybase≠0) (hy':degreeOf 1 Ybase=0)
    (ha₀:A≠0) (hz:∃i:ℕ,Z₁*B∣(L*A)^i) :
    degreeOf 1 H≤degreeOf 1 A := by
  obtain ⟨i,hi⟩:=hz
  obtain ⟨D,E,J,hd,he,hj⟩:=UniqueFactorizationMonoid.exists_reduced_factors' H A ha₀
  have nh:=ne_zero_of_dvd_ne_zero hn hh
  have h₀:J*D≠0:=by rwa [he]
  have h₁:J*E≠0:=by rwa [hj]
  have hz':degreeOf 1 D=0:=by
    by_contra hh'
    obtain ⟨P,hp,ht,hP⟩:=aspect (right_ne_zero_of_mul h₀) (Nat.pos_of_ne_zero hh')
    have hph:P∣H:=by rw [←he];exact dvd_mul_of_dvd_right hP _
    have h₃:=visit hp ht hn hl hs (hph.trans hh)
    have h₄:P∣L*A:=by
      rcases hp.dvd_or_dvd h₃ with h₅|h₅
      · exact (hp.dvd_or_dvd h₅).resolve_left
          (fun e=>ht.not_ge ((small_factor e hy 1).trans hy'.le))
      exact hp.dvd_of_dvd_pow (h₅.trans hi)
    have h₆:=(hp.dvd_or_dvd h₄).resolve_left (fun h=>hp.not_unit (hc h hph))
    rw [←hj] at h₆
    have h₇:=(hp.dvd_or_dvd h₆).resolve_right (fun h=>hp.not_unit (hd hP h))
    exact ht.ne' (ha P (by rw [←he,pow_two];exact mul_dvd_mul h₇ hP))
  rw [←he,←hj,degreeOf_mul_eq (left_ne_zero_of_mul h₀) (right_ne_zero_of_mul h₀),
    degreeOf_mul_eq (left_ne_zero_of_mul h₁) (right_ne_zero_of_mul h₁),hz',add_zero]
  exact Nat.le_add_right ..

local notation "em" => Cramer.embed k

theorem horizon_paid {N₁ P₁:Aster71.Plane.Cramer.Poly k} (hm:em M∣P₁*pderiv 0 (em M)) (hd:P₁∣N₁)
    (he:N₁=em Ybase*em (L*A)*em (Z₁*B)) :
    M∣Ybase*(L*A)*(Z₁*B)*∇₀ M := by
  have hs:=hm.trans (mul_dvd_mul_right hd (pderiv 0 (em M)))
  rw [vy_embed,he,←map_mul,←map_mul,←map_mul] at hs
  have ht:=map_dvd (Cramer.forward k) hs
  rw [Cramer.forward_embed,Cramer.forward_embed,Polynomial.C_dvd_iff_dvd_coeff] at ht
  simpa only [Polynomial.coeff_C_zero] using ht 0

end
section
local notation "em" => Cramer.embed k
local notation "η" => pderiv (2:Fin 4)
open Twin
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k} {F G Pₚ Qₚ H₀:Aster71.Plane.Cramer.Poly k} {σ:k→+*k}
set_option maxHeartbeats 1750000
set_option maxRecDepth 15000
section
namespace Sector
variable (u:Sector Γ g S T I site value F)
variable (v:Sector Γ g T S I site value (Twin.dual F))


include v in
theorem horizon_floor (hx:Aster71.Plane.Jet.Twin.Marked σ Γ g S T)
    (ha:degreeOf 0 u.W=3) (hb:degreeOf 1 u.L=4)
    {Ybase Z₁:Four k} (hsh:RoughShell u.N u.L Ybase A Z₁ B) :
    3≤degreeOf 1 A := by
  obtain ⟨M,hM,hd,hc,hf⟩:=u.horizon_basis v hx ha hb
  have hr:em (rate u.M 0)∣u.Y₀*pderiv 0 (em (rate u.M 0)):=by
    rw [←u.hme];exact u.hpart.ypart
  have hpay:=horizon_paid hr (show u.Y₀∣u.N from ⟨u.A,u.hpart.left.trans (mul_comm ..)⟩) hsh.eq
  have hn:rate u.M 0≠0:=(u.panel.width u.scene.rate_ne u.hr
    (u.scene.bounds.short 0) (u.scene.bounds.short 2)).1
  have ht:degreeOf 1 (rate u.M 0)≤100:=u.msize.symm.trans_le (u.mwidth.trans (by decide))
  exact hM.symm.trans_le (horizon_cost hn ht hpay hd hc hf hsh.nY hsh.xY hsh.nA hsh.ab)

end Sector
end
section
namespace Sector
variable (u:Sector Γ g S T I site value F)
variable (v:Sector Γ g T S I site value (Twin.dual F))

include v in
theorem square (hx:Aster71.Plane.Jet.Twin.Marked σ Γ g S T) (hs:Squarefree u.L) : False := by
  obtain ⟨hb,hb',_⟩:=u.multiple v hx
  by_cases hh:degreeOf 1 u.L≤3
  · exact Radius.rough_axis u.scene u.hr u.p u.hh u.hd u.ht u.hk u.hj u.hu u.hl u.hR
      u.hRy u.hrp u.hB u.hD u.hM u.hN u.hn u.hw u.hkick u.hbal u.hH u.hStem u.hW
      u.hInv u.hfm u.hme u.hwe u.hw₂ u.htrans u.hpart u.horiz hs (u.base v) hb hh (u.tariff v hx)
  exact Radius.cove_axis u.scene u.hr u.p u.hh u.hd u.ht u.hk u.hj u.hu u.hl u.hR
    u.hRy u.hrp u.hB u.hD u.hM u.hN u.hn u.hw u.hkick u.hbal u.hH u.hStem u.hW
    u.hInv u.hfm u.hme u.hwe u.hw₂ u.htrans u.hpart u.horiz hs (u.base v) (by omega) hb'
    (fun h=>(u.budget v hx (by omega) h).1)
    (fun ha hl {Y₁ A₁ Z₁ B₁} sh=>u.horizon_floor v hx ha hl sh)

end Sector
end
section
namespace Sector
variable (u:Sector Γ g S T I site value F)

theorem done_matched (he:Endgame k) : Aster71.Swell.MatchedLimit k := by
  intro α Γ g S T I site value F h hs σ hx H hf
  obtain ⟨u⟩:=sector_of h hs hf
  obtain ⟨v⟩:=sector_of (dual_scene h) (dual_shape hs) hf
  exact he hx hf u v

end Sector
end
end
end Aster71.Plane.Jet.Prism
end
noncomputable section
namespace Aster71.Plane.Jet.Radius
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open Cramer (Frozen incl)
open Koala29.Contact.Syl
open scoped Classical
variable {k:Type} [Field k] [Infinite k] [CharP k 2130706433]
variable {P Q F G M N W:Aster71.Plane.Cramer.Poly k} {d m n p q i:ℕ}
local notation "em" => Cramer.embed k
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
local notation "px" => Polynomial.X
local notation "pc" => Polynomial.C
local notation "xc" => Polynomial.C Polynomial.X
variable {A B U V D J K R Ybase Zeta H:Four k} {a r:k}
open Panel
section
variable {L O T₀:Four k}
variable {D₁:Four k}
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
theorem Grain.factor (h:Grain N O Ybase A Zeta B T₀ D₁) : Zeta∣O := by
  obtain ⟨T,he,_⟩:=h.zv
  rw [h.split,he]
  exact dvd_mul_of_dvd_left (dvd_mul_right ..) _

theorem Grain.live (h:Grain N O Ybase A Zeta B T₀ D₁) : ∃i:ℕ,Zeta*B∣(O*A)^i := by
  obtain ⟨i,hi⟩:=h.ab
  refine ⟨i,(dvd_mul_left _ _).trans (hi.trans (pow_dvd_pow_of_dvd ?_ i))⟩
  rw [h.split]
  exact mul_dvd_mul_right (dvd_mul_right ..) _

theorem Grain.size (h:Grain N O Ybase A Zeta B T₀ D₁) (ho:O≠0) :
    degreeOf 0 N=degreeOf 1 O+degreeOf 1 A+degreeOf 1 B+degreeOf 1 Zeta := by
  rw [h.eq,degreeOf_mul_eq (mul_ne_zero (axis_em_ne h.nY) (axis_em_ne (mul_ne_zero ho h.nA)))
    (axis_em_ne (mul_ne_zero h.nZ h.nB)),degreeOf_mul_eq (axis_em_ne h.nY)
      (axis_em_ne (mul_ne_zero ho h.nA)),panel_y,panel_y,panel_y,h.xY,
      degreeOf_mul_eq h.nZ h.nB,degreeOf_mul_eq ho h.nA]
  omega

theorem Grain.static_δ (h:Grain N O Ybase A Zeta B T₀ D₁) (s:RoughStream G N J U V L R O) :
    em B∣δ G := by
  obtain ⟨n,hn⟩:=h.ab
  have hq:=map_dvd (em) hn
  rw [map_pow] at hq
  have he:=axis_em_ne (mul_ne_zero s.nJ s.nV)
  have hm:=mul_ne_zero (axis_em_ne s.nL) (axis_em_ne s.nR)
  obtain ⟨z,hz',hh,_⟩:=head_coeff s.edge (solid_embed (s.fJ.mul s.fV)) he s.bound
  obtain ⟨m,hm'⟩:=s.gone
  have h₁:em V*lin (em (J*U)) (em (J*V))=em (J*V)*lin (em U) (em V):=by
    simp only [lin,map_mul];ring
  have h₂:em V∣em (J*V):=map_dvd _ (dvd_mul_left ..)
  have hN:N=em Ybase*em (T₀*A)*em (D₁*(Zeta*B)):=by
    rw [h.eq,h.split];simp only [map_mul];ring
  have hu:=sharp_spun_prune s.spun he hm h₁ h₂ s.ηeq hh hm' hN
    (hq.trans (pow_dvd_pow_of_dvd (dvd_mul_left ..) n))
  obtain ⟨V₀,ho,hc⟩:=h.zv
  obtain ⟨V₁,hV,hd⟩:=s.parts
  rw [h.split,ho] at hV
  have hv':Zeta*V₀*D₁*V₁≠0:=hV ▸ s.nV
  have hn₀:=right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hv'))
  have hn₁:=right_ne_zero_of_mul hv'
  have ht:(4:k)≠0:=by exact_mod_cast mt (CharP.cast_eq_zero_iff k 2130706433 4).mp (by decide)
  have hv:(4:Aster71.Plane.Cramer.Poly k)≠0:=by
    rw [←map_ofNat C 4,←map_ofNat Polynomial.C 4]
    exact (map_ne_zero_iff C (C_injective _ _)).mpr (Polynomial.C_ne_zero.mpr ht)
  have hc':IsRelPrime (em B) (C z*4*em V₁) := by
    apply axis_horizontal (h.hz.part (dvd_mul_left ..)) h.fB
      (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hz') hv) (axis_em_ne hn₁))
    apply Nat.eq_zero_of_le_zero
    apply (degreeOf_mul_le ..).trans
    rw [panel_y,hd,add_zero]
    apply (degreeOf_mul_le ..).trans
    rw [←map_ofNat C 4]
    simp
  have hr:=sharp_horizontal (h.hz.part (dvd_mul_left ..)) h.fB hn₀ hc
  apply (hc'.mul_right hr).dvd_of_dvd_mul_left
  apply (mul_dvd_mul_iff_left (axis_em_ne h.nZ)).mp
  apply (mul_dvd_mul_iff_left (axis_em_ne (h.rad s.nO).2.1)).mp
  rw [hV] at hu
  simp only [map_mul] at hu
  convert hu using 1
  ring


end
section
local notation "nn" => (132162:ℕ)
local notation "ma" => Cramer.altitude 132162
variable {ι:Type} {I:Finset ι} {site value:ι→k} {v:ι→ℕ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
theorem Grain.height (h:Grain N O Ybase A Zeta B T₀ D₁) (s:RoughStream G N J U V L R O)
    (hl:limited d 2 2 G) (hg:degreeOf 2 G=1) (hi:Set.InjOn site I) (value:ι→k) :
    (∑i∈I,axisOrdAt (site i) (value i) Ybase)+ma (em R)+ma (em T₀)+ma (em D₁)+ma (em A)+ma (em Zeta)+ma (em B)+nn ≤
    altitude nn G := by
  obtain ⟨P,Q,hpq,hp,hq,_⟩:=linear_parts hl hg
  have hη:η G=Q:=by rw [hpq,map_add,pderiv_mul,hp.deriv,hq.deriv,pderiv_X_self];ring
  have hQ:=hη.symm.trans s.ηeq
  have h₀:=axis_h_top hp hpq (show Q≠0 by rw [hQ];exact mul_ne_zero s.nN (axis_em_ne s.nR)) nn
  rw [hQ,Cramer.altitude_mul s.nN (axis_em_ne s.nR),h.eq,
    Cramer.altitude_mul (mul_ne_zero (axis_em_ne h.nY) (axis_em_ne (mul_ne_zero s.nO h.nA)))
      (axis_em_ne (mul_ne_zero h.nZ h.nB)),Cramer.altitude_mul (axis_em_ne h.nY) (axis_em_ne (mul_ne_zero s.nO h.nA)),
    map_mul,map_mul,Cramer.altitude_mul (axis_em_ne s.nO) (axis_em_ne h.nA),
    Cramer.altitude_mul (axis_em_ne h.nZ) (axis_em_ne h.nB)] at h₀
  obtain ⟨ht,hD,_,_⟩:=h.rad s.nO
  rw [h.split,map_mul,Cramer.altitude_mul (axis_em_ne ht) (axis_em_ne hD)] at h₀
  have h₁:=axis_vertical (value:=value) (w:=fun i=>axisOrdAt (site i) (value i) Ybase)
    h.nY h.xY hi (fun i _=>(axis_probe _ _ h.nY).low)
  omega



end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
theorem Grain.trail (h:Grain N O Ybase A Zeta B T₀ D₁) (ho:O≠0) (hh:Jet.Radius.Horizontal O) (a r:k) :
    Dune.Trail (degreeOf 1 O) (degreeOf 1 Zeta) (axisOrdAt a r O) (roughFlag a r O)
      (axisOrdAt a r Zeta) := by
  obtain ⟨T,he⟩:=h.factor
  have ht:T≠0:=right_ne_zero_of_mul (show Zeta*T≠0 from he ▸ ho)
  have hH:=hh.part (show T∣O by rw [he];exact dvd_mul_left ..)
  have hz:=axis_probe a r h.nZ
  have hq:=axis_probe a r ht
  have hs:=axis_probe a r ho
  have hw:=(hH.ceiling hq).1
  have hd:degreeOf 1 O=degreeOf 1 Zeta+degreeOf 1 T:=by rw [he,degreeOf_mul_eq h.nZ ht]
  have hv:axisOrdAt a r O=axisOrdAt a r Zeta+axisOrdAt a r T:=by rw [he,axis_probe_mul _ _ h.nZ ht]
  have hZ:=hh.part (show Zeta∣O from ⟨T,he⟩)
  refine ⟨(hh.ceiling hs).1,by unfold roughFlag;split <;> omega,
    (hZ.ceiling hz).1,by omega,by omega,?_⟩
  intro hf
  have hn:¬Sharp (Cubic.Grid.Arc.spot a r O) (axisOrdAt a r O):=by intro hp;simp [roughFlag,hp] at hf
  obtain ⟨h₁,h₂,_⟩:=axis_full hs (hh.fiber_ne _ _) (spot_degree ..) hn
  refine ⟨h₁,h₂,?_,?_⟩
  · intro h₃
    obtain ⟨_,_,_⟩:=axis_full hq (hH.fiber_ne _ _) (spot_degree ..) (rough_nonsharp ho hh he hn h₃)
    omega
  intro h₃
  have hd':=rough_nonsharp ho hh (he.trans (mul_comm ..)) hn (by omega)
  obtain ⟨hu,hw,_⟩:=axis_full hz (hZ.fiber_ne _ _) (spot_degree ..) hd'
  exact ⟨hu,hw⟩



variable {v w b c x g:ℕ}

theorem Grain.chart (h:Grain N O Ybase A Zeta B T₀ D₁) (ho:Fixed O) (a r:k) :
    lens a r N=Cubic.Grid.Arc.spot a r Ybase*(Cubic.Grid.Arc.spot a r O*Cubic.Grid.Arc.spot a r A)*(Cubic.Grid.Arc.spot a r Zeta*Cubic.Grid.Arc.spot a r B) := by
  rw [h.eq,map_mul,map_mul,lens_rate _ _ h.fY.1,lens_rate _ _ (ho.mul h.fA).1,
    lens_rate _ _ (h.fZ.mul h.fB).1,map_mul,map_mul]

theorem Grain.lifted (h:Grain N O Ybase A Zeta B T₀ D₁) (ho:Fixed O)
    (hy:ExactAt (Cubic.Grid.Arc.spot a r Ybase) w) (hO:ExactAt (Cubic.Grid.Arc.spot a r O) g)
    (ha:ExactAt (Cubic.Grid.Arc.spot a r A) x) (hb:ExactAt (Cubic.Grid.Arc.spot a r Zeta) b) (hc:ExactAt (Cubic.Grid.Arc.spot a r B) c) :
    ExactAt (lens a r N) (w+(g+x)+(b+c)) ∧ ExactRay a r N (w+(g+x)+(b+c)) := by
  have ht:N=em (Ybase*(O*A)*(Zeta*B)):=by simp only [h.eq,map_mul]
  have hf:=((h.fY.mul (ho.mul h.fA)).mul (h.fZ.mul h.fB)).1
  have hu:=axis_level_mul (axis_level_mul hy (axis_level_mul hO ha)) (axis_level_mul hb hc)
  rw [ht,lens_rate _ _ hf]
  exact ⟨hu,(contact_ray hf ..).mp (contact_exact.mpr hu)⟩

theorem Grain.point (h:Grain N O Ybase A Zeta B T₀ D₁) (s:RoughStream G N J U V L R O)
    (hv:v≤14) (ht:tick a^v∣tube a r G) :
    Dune.Point (degreeOf 1 R) (degreeOf 1 O) (degreeOf 1 A) (degreeOf 1 Zeta) (degreeOf 1 B) v
      (axisOrdAt a r Ybase) (axisOrdAt a r O) (roughFlag a r O) (axisOrdAt a r A)
      (axisOrdAt a r R) (axisOrdAt a r Zeta) (axisOrdAt a r B)
      (roughWeight a r U V R O) (axisMark a r A) (axisCost a r B v) := by
  have hy:=axis_probe a r h.nY
  have ho:=axis_probe a r s.nO
  have ha:=axis_probe a r h.nA
  have hb:=axis_probe a r h.nB
  have hc:=axis_probe a r h.nZ
  obtain ⟨hl,hr⟩:=h.lifted s.fO hy ho ha hc hb
  have hm:∃i:ℕ,Cubic.Grid.Arc.spot a r Zeta*Cubic.Grid.Arc.spot a r B∣(Cubic.Grid.Arc.spot a r O*Cubic.Grid.Arc.spot a r A)^i:=by
    obtain ⟨i,hi⟩:=h.live
    exact ⟨i,by simpa only [map_mul,map_pow] using map_dvd (Cubic.Grid.Arc.spot a r) hi⟩
  have hz:Zeta∣O:=h.factor
  have hh:roughFlag a r O=0 → Sharp (Cubic.Grid.Arc.spot a r O) (axisOrdAt a r O):=by
    intro he;by_contra hn;simp [roughFlag,hn] at he
  refine Dune.capture (h.trail s.nO s.hO a r) hy ha hb hc (h.ha.fiber_ne _ _)
    ((h.hz.part (dvd_mul_left ..)).fiber_ne _ _) hm (map_dvd _ hz) hh
    (spot_degree ..) (spot_degree ..) (s.probe a r) (s.fuel a r) ?_ ?_
  · by_contra! hn
    apply (hr.mul (axis_probe_ray a r s.nR s.fR)).2
    rw [←s.ηeq]
    exact drop ((pow_dvd_pow _ hn).trans ht)
  intro hz he
  rw [←h.chart s.fO a r]
  exact s.raise (hh hz) hl hr ((pow_dvd_pow _ he).trans ht) (by omega)


theorem Grain.localPoint (h:Grain N O Ybase A Zeta B T₀ D₁) (s:RoughStream G N J U V L R O)
    (hv:v≤14) (ht:tick a^v∣tube a r G) :
    Repeat.Local (degreeOf 1 R) (degreeOf 1 T₀) (degreeOf 1 D₁) (degreeOf 1 A)
      (degreeOf 1 Zeta) (degreeOf 1 B) v
      (axisOrdAt a r Ybase) (axisOrdAt a r T₀) (axisOrdAt a r D₁) (roughFlag a r T₀) (axisOrdAt a r A)
      (axisOrdAt a r R) (axisOrdAt a r Zeta) (axisOrdAt a r B)
      (roughWeight a r U V R O) (axisMark a r A) (axisCost a r B v) := by
  obtain ⟨hn,hd,hn₀,hd₀⟩:=h.rad s.nO
  have hp:=h.point s hv ht
  have hb:degreeOf 1 O=degreeOf 1 T₀+degreeOf 1 D₁:=by rw [h.split,degreeOf_mul_eq hn hd]
  have hg:axisOrdAt a r O=axisOrdAt a r T₀+axisOrdAt a r D₁:=by
    rw [h.split,axis_probe_mul _ _ hn hd]
  rw [hb,hg,h.same s.nO a r] at hp
  have he:=axis_probe a r hn
  have hh:=s.hO.part hn₀
  refine ⟨(hh.ceiling he).1,((s.hO.part hd₀).ceiling (axis_probe a r hd)).1,?_,hp⟩
  intro h₁
  have hns:¬Sharp (Cubic.Grid.Arc.spot a r T₀) (axisOrdAt a r T₀):=by
    intro hs;simp [roughFlag,hs] at h₁
  obtain ⟨h₂,h₃,_⟩:=axis_full he (hh.fiber_ne _ _) (spot_degree ..) hns
  exact ⟨h₂,h₃⟩

end
section
local notation "nn" => (132162:ℕ)
local notation "ma" => Cramer.altitude 132162
variable {ι:Type} {I:Finset ι} {site value:ι→k} {v:ι→ℕ}
variable {g:k→Polynomial k} {S T:k→k} {Γ:Finset k}
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
section
theorem Grain.close (h:Grain N O Ybase A Zeta B T₀ D₁) (s:RoughStream G N J U V L R O)
    (h₀:Scene Γ g S T I site value F)
    (hg:Prime G) (hw:degreeOf 2 G=1) (hl:limited d 2 2 G)
    (hd:weightedTotalDegree total G=d) (hd':d≤12) (hu:∀i,v i≤d+2)
    (ht:∀i∈I,tick (site i)^v i∣tube (site i) (value i) G)
    (hv:100*altitude nn G< sharpSlope d*(∑i∈I,v i)+sharpFee d)
    (hb:4≤degreeOf 1 O) (h₅:degreeOf 1 O=5 → degreeOf 1 R=6)
    (h₄:degreeOf 1 R≤4 → ThreePart O L) (hsq:¬Squarefree O)
    (hns:¬∀a r:k,∃j:ℕ,Sharp (Cubic.Grid.Arc.spot a r O) j) : False := by
  obtain ⟨hT,hD,ht',hd₁⟩:=h.rad s.nO
  have hh:=s.hO.part ht'
  have hi:=h₀.sites
  have he:degreeOf 1 O=degreeOf 1 T₀+degreeOf 1 D₁:=by rw [h.split,degreeOf_mul_eq hT hD]
  obtain ⟨hP,hC⟩:=h.proper s.nO s.hO hsq hns
  have hs:=s.cap
  rw [h.size s.nO,hd] at hs
  have hA:degreeOf 1 R≤4 → 3≤degreeOf 1 A:=fun hy=>h.three s (h₄ hy)
  have hR:3≤degreeOf 1 R:=by
    obtain ⟨P,hP',hP₀⟩:=s.parts
    have hv:=s.ord
    have hn:O*P≠0:=hP' ▸ s.nV
    rw [hP',degreeOf_mul_eq s.nO (right_ne_zero_of_mul hn),hP₀] at hv
    omega
  have hh₁:=s.high
  have h₁:=h.static_δ s
  have h₂:em B∣η G:=by
    rw [s.ηeq,h.eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (map_dvd (em) (dvd_mul_left ..)) _) _
  have h₃:=axis_cost hg hw hl hd h.nB h.fB (h.hz.part (dvd_mul_left ..))
    (by omega) h₁ h₂ hi ht
  have hx:=axis_disc_cover (value:=value) (w:=fun i=>axisOrdAt (site i) (value i) A)
    h.nA h.sa.of_mul_right h.ha (by omega) hi (fun i _=>axis_probe _ _ h.nA)
  refine Repeat.exclude (w:=fun i=>axisOrdAt (site i) (value i) Ybase)
    (p:=fun i=>axisOrdAt (site i) (value i) R) (x:=fun i=>axisOrdAt (site i) (value i) A)
    (y:=fun i=>axisOrdAt (site i) (value i) B) (z:=fun i=>axisOrdAt (site i) (value i) Zeta)
    (g:=fun i=>axisOrdAt (site i) (value i) T₀) (u:=fun i=>axisOrdAt (site i) (value i) D₁)
    (t:=fun i=>roughFlag (site i) (value i) T₀) (W:=fun i=>roughWeight (site i) (value i) U V R O)
    (F:=fun i=>axisMark (site i) (value i) A) (Q:=fun i=>axisCost (site i) (value i) B (v i))
    h₀.size hd' hR hP hC (by omega) (by omega) (by omega) (fun h=>h₅ (he.trans h)) hA
    (axis_min hg.ne_zero hd) (measure_own R s.nR nn) (measure_own T₀ hT nn) (measure_own D₁ hD nn)
    (measure_own A h.nA nn) (measure_own Zeta h.nZ nn) (measure_own B h.nB nn)
    (h.height s hl hw hi value) (s.weight (by omega) hi value nn)
    (rough_disc_O hT hh h.sa.of_mul_left (by omega) hi value) hx ?_
    (rough_fee h₀ hT hh (by omega) (by omega))
    (sharp_fee h₀ h.nA (by omega)) (sharp_fee h₀ h.nZ (by omega)) (sharp_fee h₀ hD (by omega))
    h₃ hv (fun i hi'=>h.localPoint s (by have:=hu i;omega) (ht i hi'))
  intro hb hc
  have hj:=rough_disc_J hT hh h.sa.of_mul_left (by omega) (h.div s.nO s.hO hc) hc.le hi value
  simpa only [hb,hc,Dune.disc] using hj

end
section
theorem RoughStream.repeated (s:RoughStream G N J U V L R O)
    (h:Scene Γ g S T I site value F)
    (p:Projected Γ g S T F P Q G (weightedTotalDegree Cramer.total F) 2)
    (hd:weightedTotalDegree total G≤12) (ht:degreeOf 3 G=2)
    (hb:4≤degreeOf 1 O) (h₅:degreeOf 1 O=5 → degreeOf 1 R=6)
    (h₄:degreeOf 1 R≤4 → ThreePart O L) (hsq:¬Squarefree O)
    (hns:¬∀a r:k,∃j:ℕ,Sharp (Cubic.Grid.Arc.spot a r O) j) : False := by
  obtain ⟨μ,hμ,hu⟩:=Sieve.data_of_prime p.prime p.linear rfl s.heat ht h.sites
    (fun z hz=>h.degrees z (mem_filter.mp hz).1) p.runs
  have hl:3≤weightedTotalDegree total G:=by have:=s.cap;have:=s.sR;omega
  obtain ⟨Ybase,A,Zeta,B,T₀,D₁,H⟩:=s.grain
  exact H.close s h p.prime p.linear hμ.size rfl hd hu hμ.lower
    (sharp_offer h p hμ hu hl hd) hb h₅ h₄ hsq hns

end
end
end
section
local notation "nn" => (132162:ℕ)
local notation "ma" => Cramer.altitude 132162
variable {L:Four k} {ι:Type} {I:Finset ι} {site value:ι→k} {v:ι→ℕ}
variable {g:k→Polynomial k} {S T:k→k} {Γ:Finset k}
variable {A₀ B₀ C₀:Aster71.Plane.Cramer.Poly k}
set_option maxHeartbeats 1350000
set_option maxRecDepth 9000
theorem high_repeat (h:Scene Γ g S T I site value F) (hr:Panel.Ranked F)
    (p:Projected Γ g S T F P Q G (weightedTotalDegree Cramer.total F) 2)
    (hh:weightedTotalDegree heat G=2) (hd:weightedTotalDegree total G≤12)
    (ht:degreeOf 3 G=2)
    (hk:Tag.Pure K) (hj:Fixed J) (hu:Fixed U) (hl:Fixed L) (hR:Fixed R)
    (hRy:degreeOf 1 R=0) (hrp:IsRelPrime U (L*R))
    (hB:rate F 1=K*(L*J*U)) (hD:rate F 2=K*(L*J*(L*R)))
    (hM:em (Aster71.Plane.Jet.Radius.axis (rate F 0) K)=M*W) (hN:η G=N*W)
    (hn:Solid N) (hw:Aster71.Plane.Jet.Radius.Cleared W) (hkick:W∣kick G)
    (hc:Balance (em (L*J*(L*R))) (M*W) G)
    (hH:H≠0) (hStem:stem (rate W 0)=L*R*H)
    (hW:degreeOf 1 H+degreeOf 1 (L*R)+2≤2*degreeOf 0 W)
    (hInv:invariant U (L*R) (rate W 0) (pderiv 3 (rate W 0)))
    (hfm:Fixed (rate M 0)) (hme:M=em (rate M 0)) (hwe:W=em (rate W 0))
    (hw₂:degreeOf 2 (rate W 0)=0)
    (htrans:∃J₀:Four k,Fixed J₀ ∧ J₀≠0 ∧ invariant U (L*R) J₀ (rate M 0*rate W 0))
    (hpart:Partition N M (lin (em (L*J*U)) (em (L*J*(L*R)))) A₀ B₀ C₀)

    (hho:Jet.Radius.Horizontal L) (hbase:em L∣A₀) (hsq:¬Squarefree L)
    (hns:¬∀a b:k,∃j:ℕ,Sharp (Cubic.Grid.Arc.spot a b L) j) (hbl:4≤degreeOf 1 L) (hb:degreeOf 1 L≤5)
    (hb5:degreeOf 1 L=5 → degreeOf 0 N=5 ∧ degreeOf 0 W=6)
    (hs7:degreeOf 1 L=4 → degreeOf 0 W≤4 → 7≤degreeOf 0 N)
    (hx:degreeOf 1 L=4 → degreeOf 0 N=7 → degreeOf 0 W≤4 →
      degreeOf 0 C₀=3 ∧ IsRelPrime (em L) M)
    (hlo:degreeOf 0 W=3 → degreeOf 1 L=4 →
      ∃M₀:Four k, degreeOf 1 M₀=3 ∧ M₀∣rate M 0 ∧ IsRelPrime L M₀ ∧
      ∀D:Four k,D^2∣M₀ → degreeOf 1 D=0) : False := by
  by_cases ha:degreeOf 0 W≤1
  · exact small_axis_core h hr h.near p hh hd ht hn hN ha
  have he:degreeOf 0 W=degreeOf 1 (rate W 0):=by
    conv_lhs=>rw [hwe,panel_y]
  obtain ⟨hnn,_,hcap⟩:=eta_load p.linear hN
  have hln:L≠0:=by intro he;rw [he] at hbl;simp at hbl
  have hd':em L∣N:=hbase.trans ⟨_,hpart.left⟩
  have hc₀:degreeOf 1 (rate W 0)=degreeOf 1 L → 3*degreeOf 1 L+2≤2*degreeOf 0 N:=by
    intro hv
    by_cases h₅:degreeOf 1 L=5
    · obtain ⟨_,_⟩:=hb5 h₅;omega
    have :=hs7 (by omega) (by omega)
    omega
  have hpart':=hpart
  rw [hme,hwe] at hM hc
  rw [hme] at hpart'
  rw [hwe] at hN hkick hw
  have st:=rough_stream h p (h.seven hr) h.near hh ht hk (hl.mul hj) hu (hl.mul hR) hrp
    hB hD hM hN hkick hc hn hfm hw₂ (by omega) hw hpart' htrans hInv ⟨H,hH,hStem⟩
    (by omega) hl hln hho hd' ⟨R,rfl,hRy⟩ (by omega) hb hc₀
  refine st.repeated h p hd ht hbl (fun h₅=>he.symm.trans (hb5 h₅).2) ?_ hsq hns
  intro hle
  have hb₀:degreeOf 1 L=4:=by
    by_contra hn
    have :=(hb5 (by omega)).2
    omega
  have hrl:=right_ne_zero_of_mul st.nV
  have hs:=st.ord
  rw [degreeOf_mul_eq hln hrl,hb₀,hRy] at hs
  by_cases h₃:degreeOf 0 W=3
  · exact hlo h₃ hb₀
  have h₄:=hs7 hb₀ (by omega)
  obtain ⟨hc₁,hc₂⟩:=hx hb₀ (by omega) (by omega)
  exact repeat_base hpart hc₁ hc₂

end
end Aster71.Plane.Jet.Radius
end
set_option maxHeartbeats 1750000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Aster71.Plane.Jet.Prism
open MvPolynomial Finset Cubic.Grid.Arc Cubic.Grid.Arc.Tag Sieve QuadTaylor.Euler.Simple Radius Panel
open scoped Classical
variable {k:Type} [Field k] [Infinite k] [CharP k 2130706433]
variable {A B E D U V P Q L M J W K R H N:Four k}
local notation "∇₀" => pderiv (1:Fin 4)
local notation "∂ₛ" => pderiv (2:Fin 4)
local notation "∂ₜ" => pderiv (3:Fin 4)
local notation "τ" => Tag.transport
variable {s t:k} {a d:ℕ}
local notation "em" => Cramer.embed k
local notation "η" => pderiv (2:Fin 4)
open Twin
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k} {F G Pₚ Qₚ H₀:Aster71.Plane.Cramer.Poly k} {σ:k→+*k}
namespace Sector
variable (u:Sector Γ g S T I site value F)

theorem endgame : Endgame k := by
  intro α Γ g S T I site value F H σ hx ho u v
  by_cases hs:Squarefree u.L
  · exact u.square v hx hs
  obtain ⟨hb,hb₅,_⟩:=u.extent v hx
  have hbl:4≤degreeOf 1 u.L:=by
    by_contra! h
    exact hs ((u.multiple v hx).2.2 (by omega))
  refine Radius.high_repeat u.scene u.hr u.p u.hh u.hd u.ht u.hk u.hj u.hu u.hl u.hR
    u.hRy u.hrp u.hB u.hD u.hM u.hN u.hn u.hw u.hkick u.hbal u.hH u.hStem u.hW
    u.hInv u.hfm u.hme u.hwe u.hw₂ u.htrans u.hpart
    u.horiz (u.base v) hs (u.actual v hx) hbl hb hb₅ ?_ ?_ (u.horizon_basis v hx)
  · intro h₄ ha
    have := (u.budget v hx (by omega) (by omega)).1
    omega
  intro h₄ h₇ ha
  obtain ⟨hy,hc⟩:=u.equality v hx (by omega) (by omega) (by omega)
  exact ⟨by omega,hc⟩

theorem finish : Aster71.Swell.MatchedLimit k := done_matched endgame

end Sector
end Aster71.Plane.Jet.Prism
end
