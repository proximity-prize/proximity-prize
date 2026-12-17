import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertPrice51
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401ContactKerD FifthJet Sections51 Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {I:Type} [Fintype I] {h H f B:L[X][X]} {e d₀ g w c:ℕ} {P Q:I→ L[X]}
    {a p:I→ℕ} {x:L} {z:ℝ}

def lowCharge (z:ℝ):ℝ:=if z=13/2 then 37 else 47
def lowScope (h B:L[X][X]) (e:ℕ) (P Q:I→ L[X]) (a p:I→ℕ) (g:ℕ) (z:ℝ):ℝ:=
  let n:ℝ:=Fintype.card I
  let η:=z*141/200-3
  6*(z/n)*(∑i,(a i:ℝ))+
  6*(z/n)*η*(∑i,(p i:ℝ))+
  (38/3+4*z*(1-141/200)-2*(e:ℝ)/3)*(g:ℝ)-
  ((resultant h B 4 e).rootMultiplicity 0:ℝ)-
  3*(z/n)^2*(∑i,∑j,kernel P Q (capW a p g 0) i j)

variable [Nonempty I] [Infinite L]
theorem lowTariff (v:Bench h B e P Q a p x g)
    (hz:z=13/2∨z=7) (fac:h=C (X^d₀)*H)
    (r:Repair H B e P Q (shade a d₀) p w (2*g) c 0) (hc:c≤1)
    (gc:c=0→g≤1) (hw:3≤w):
    lowScope h B e P Q a p g z≤lowCharge z +12*((w:ℝ)-3)+29*d₀:=by
  obtain ⟨_,eq,rc⟩:=v.toWall.reduce fac
  have cap (i:I):3*shade a d₀ i+2*g+c*p i≤capW a p g 0 i:=by
    unfold capW capV
    have:=Nat.mul_le_mul_right (p i) hc
    have:=eq i
    omega
  have pm (i:I):p i≤capW a p g 0 i:=by unfold capW capV;omega
  have m:=r.tariff cap pm (z*141/200-3) (z/Fintype.card I)
    (by rcases hz with rfl|rfl <;> linarith only [show (c:ℝ)≤1 by exact_mod_cast hc])
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at m
  push_cast at m
  have n:(Fintype.card I:ℝ)≠0:=by positivity
  have ss:(∑i,(a i:ℝ))=∑i,((shade a d₀ i:ℝ)+(d₀:ℝ)):=by
    exact Finset.sum_congr rfl fun i _=>by exact_mod_cast eq i
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
  have pay:lowScope h B e P Q a p g z≤
      3*(z*141/200-3)^2+(6*(z*141/200-3)-(c:ℝ))*w+
      (2-2*(c:ℝ))/3*g+(6*z-(e:ℝ))*d₀:=by
    unfold lowScope
    simp only [ss,rc,Nat.cast_add,Nat.cast_mul,Nat.cast_zero]
    have n' := div_mul_cancel₀ z n
    linarith only [m,congrArg (fun t:ℝ=>t*d₀) n',congrArg (fun t:ℝ=>t*g) n']
  have he:(13:ℝ)≤e:=by exact_mod_cast v.room
  have hd:=mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) d₀)
  refine pay.trans ?_
  rcases show c=0∨c=1 by omega with rfl|rfl
  · have hg:(g:ℝ)≤1:=by exact_mod_cast gc rfl
    rcases hz with rfl|rfl <;> norm_num [lowCharge] <;>
      linarith only [hd,hg,Nat.cast_nonneg (α:=ℝ) w,Nat.cast_nonneg (α:=ℝ) d₀,
        show (3:ℝ)≤w by exact_mod_cast (show 3≤w by omega)]
  rcases hz with rfl|rfl <;> norm_num [lowCharge] <;>
    linarith only [hd,Nat.cast_nonneg (α:=ℝ) w,Nat.cast_nonneg (α:=ℝ) d₀,
      show (3:ℝ)≤w by exact_mod_cast (show 3≤w by omega)]

include N in
theorem Bench.lowQuote (v:Bench h B e P Q a p x g)
    (hz:z=13/2∨z=7)
    (fac:h=C (X^d₀)*H) (pr:H.map (evalRingHom 0)≠0)
    {A₄ A₂ A₀ r:L[X]}
    (src:h=C A₄*X^4+C A₂*X^2+C A₀)
    (fd:f.natDegree≤5) (rk:X^(2*g)∣r)
    (y:I→ FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
    (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
    (recov:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i))):
    lowScope h B e P Q a p g z≤lowCharge z + 48*d₀ +
      (if d₀=0 ∧ X^2∣A₂∧X^4∣h.eval (C x) then 16 else 0):=by
  obtain ⟨v',eq,_⟩:=v.toWall.reduce fac
  let u:Bench H B e P Q (shade a d₀) p x g:=⟨v',v.room,v.hit,v.prim,
    fun i=>(pow_dvd_pow _ (by have:=eq i; omega:3*shade a d₀ i+2*g≤3*a i+2*g)).trans (v.raw i)⟩
  have fix (hg:2≤g):PatchFee H B e P Q (shade a d₀) x (2*g) 1 0:=by
    simp only [PatchFee,pow_zero,map_one,one_mul]
    by_cases hd:d₀=0
    · have same:h=H:=by simpa only [hd,pow_zero,map_one,one_mul] using fac
      have kh(i:I):X^(shade a d₀ i)∣form H 4 (P i) (Q i):=by
        rw [v'.eq];simpa using pow_rootMultiplicity_dvd (form H 4 (P i) (Q i)) (0:L)
      rw [same] at slo recov
      exact thickFix N x P Q (shade a d₀) v'.hd.le fd v.bd v.room v.qn v.pq
        y ye slo recov (by omega) rk kh
    refine ⟨0,fun _=>dvd_zero _,by simpa using v.bd,?_⟩
    intro i _
    simp only [mul_zero,add_zero]
    exact (pow_dvd_pow _ (by have:=eq i;omega:3*shade a d₀ i+2*g+1≤3*a i+2*g)).trans (v.raw i)
  have pay (j:ℕ) (hw:3≤j) (tr:Trial H 4 P Q p j):
      lowScope h B e P Q a p g z≤lowCharge z+12*((j:ℝ)-3)+29*d₀:=by
    let c:=if g≤1 then 0 else 1
    have r':Repair H B e P Q (shade a d₀) p j (2*g) c 0:=by
      refine u.repair (fun _=>pr) tr (fun _=>rfl) ?_
      unfold c
      split
      · intro t;omega
      · intro _;exact fix (by omega)
    exact lowTariff v hz fac r' (by unfold c;split<;>omega) (by unfold c;split<;>omega) hw
  by_cases ht:d₀=0 ∧ ¬(X^2∣A₂∧X^4∣h.eval (C x))
  · have same:h=H:=by simpa only [ht.1,pow_zero,map_one,one_mul] using fac
    have sp:=slope3 (x:=x) src (fun a b=>ht.2 ⟨a,b⟩)
    rw [same] at sp
    refine (pay 3 le_rfl (makeTrial v'.hd v.hit sp)).trans ?_
    simp [ht.1,ht.2]
  refine (pay 4 (by decide) (makeTrial v'.hd v.hit (slope4 (split51 src fac) pr x))).trans ?_
  by_cases hd:d₀=0
  · have m:X^2∣A₂∧X^4∣h.eval (C x):=by tauto
    norm_num [hd,m]
  have hd':(1:ℝ)≤d₀:=by exact_mod_cast (show 1≤d₀ by omega)
  norm_num [hd];linarith

end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
