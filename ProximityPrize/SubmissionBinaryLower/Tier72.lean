import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertPrice51
set_option linter.all false

section
set_option maxHeartbeats 720000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6401ContactKerD B6407Prefix Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
section
open B6401KerD2
variable {w t:ℕ} {g B:L[X][X]}
structure Tier72 (w t:ℕ) (g B:L[X][X]) where
  G:ℕ
  J:ℕ
  d:ℕ
  e:ℕ
  gd:g.natDegree≤ d
  bd:B.natDegree≤ e
  top:g.natDegree=d∨B.natDegree=e∧B≠0
  low:2*d+14≤ e
  high:e≤2*d+15
  dm:d≤8
  /-- When the top coefficient is present, retain the exact weight inequality. -/
  bg:(e=2*d+15→ 2*(d*w)+2*w≤2*G+3*t)
  ge:2*G+3*(4*w+t)+w≤ J+2
  le:J+1≤2*G+3*(4*w+t)+w
  lead:d*w≤ G+14116
  gc:WeightedCap w G g
  bc:WeightedCap w J B
  reach:(∃j:ℕ,g.coeff j≠0∧(g.coeff j).natDegree+j*w=G)∨(∃j:ℕ,B.coeff j≠0∧(B.coeff j).natDegree+j*w=J)
omit [CharP L 2] in
theorem tier_of72 (gn:g≠0) (gd:g.natDegree≤8) (bd:B.natDegree≤31)
  (wl:1048575≤ w) (tu:t≤358936):Nonempty (Tier72 w t g B):=by
  let d:=max g.natDegree ((B.natDegree-14)/2)
  let e:=max B.natDegree (2*d+14)
  let z:=3*(4*w+t)+w
  let G:=max (wdegBi w g) ((wdegBi w B+2-z)/2)
  let J:=max (wdegBi w B) (2*G+z-2)
  have gd':g.natDegree≤ d:=le_max_left _ _
  have bd':B.natDegree≤ e:=le_max_left _ _
  have lo:2*d+14≤ e:=le_max_right _ _
  have dg:wdegBi w g≤ G:=le_max_left _ _
  have db:wdegBi w B≤ J:=le_max_left _ _
  have le:J+1≤2*G+3*(4*w+t)+w:=by unfold J G z;omega
  have ge:2*G+3*(4*w+t)+w≤ J+2:=by unfold J z;omega
  have top:g.natDegree=d∨B.natDegree=e∧B≠0:=by
   by_cases n:B=0
   ·left;unfold d;rw[n,natDegree_zero];omega
   by_cases r:g.natDegree=d
   ·exact Or.inl r
   right;refine ⟨?_,n⟩
   unfold e d;unfold d at r
   omega
  have bg (ep:B.natDegree=e) (k:ℕ) (kb:2*d+14+k≤ e):
    (2*d+14+k)*w≤ J:=(Nat.mul_le_mul_right w (kb.trans_eq ep.symm)).trans ((weight_min B w).trans db)
  refine ⟨⟨G,J,d,e,gd',bd',top,lo,by unfold e d;omega,by unfold d;omega,?_,ge,le,?_,
    fun j n=>(full_cap g w j n).trans dg,fun j n=>(full_cap B w j n).trans db,?_⟩⟩
  ·intro eq
   have ep:B.natDegree=e:=by unfold e at *;omega
   have h:=bg ep 1 (by omega)
   rw[show (2*d+14+1)*w=2*(d*w)+15*w by ring] at h
   omega
  ·rcases top with a|⟨ep,_⟩
   ·rw[←a];exact ((weight_min g w).trans dg).trans (Nat.le_add_right _ _)
   have h:=bg ep 0 (by omega)
   rw[show (2*d+14+0)*w=2*(d*w)+14*w by ring] at h
   omega
  by_cases n:G=wdegBi w g
  ·left;rw[n];exact reach_top g gn w
  right
  have je:J=wdegBi w B:=by unfold J G;unfold G at n;omega
  have bn:B≠0:=by
   intro z'
   rw[z'] at je
   simp[wdegBi] at je
   omega
  rw[je]
  exact reach_top B bn w
end
open B6401KerD2
omit [CharP L 2] in
theorem vert_of72 {g B:L[X][X]} {w t:ℕ}
  (gn:g≠0) (gd:g.natDegree=0) (bd:B.natDegree≤15)
  (wl:1048575≤ w) (tu:t≤358936):Nonempty (Vert w t g B):=by
  obtain ⟨c⟩:=tier_of72 gn (by omega) (by omega:B.natDegree≤31) wl tu
  let e:=max 13 B.natDegree
  refine ⟨⟨c.G,c.J,e,le_max_left _ _,max_le (by decide) bd,gd,le_max_right _ _,c.ge,c.le,c.gc,c.bc,c.reach,?_,by unfold e;omega⟩⟩
  intro a
  rw[show e=B.natDegree from max_eq_right (by unfold e at a;omega)]
  exact (weight_min B w).trans (Sheet.cap_w c.bc)
section
local notation "F" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] F
local notation "V("y")" => eval₂RingHom ψ y
variable {K:Type} [Field K] [Algebra K L] [Algebra.IsAlgebraic K L]
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
variable {g B:K[X][X]} {w t:ℕ} {P Q:I→ L[X]}
omit [CharP L 2] in
theorem Tier72.assemble (a:Tier72 w t (g.map μ) (B.map μ)) (gn:g≠0) (cp:IsRelPrime B (g^2))
  (qn:∀i,Q i≠0) (pq:∀i,IsCoprime (P i) (Q i))
  (pd:∀i,(P i).natDegree≤ w+(Q i).natDegree)
  (an:∀i,V(ψ (P i)/ψ (Q i)) (g.map μ)≠0)
  (sep:Function.Injective (fun i=>ψ (P i)/ψ (Q i))):
  Sheet w a.G a.J a.d a.e (g.map μ) (B.map μ) P Q:=by
  have r:IsRelPrime B g:=cp.of_dvd_right (dvd_pow_self _ (by decide))
  have n:g.map μ≠0:=fun z=>gn (Polynomial.map_injective μ (Polynomial.map_injective ι (ι).injective) (by rwa [Polynomial.map_zero]))
  have lead:a.d*w≤a.G ∨ a.e*w≤a.J:=by
   rcases a.top with dg|⟨db,_⟩
   ·left;rw[←dg];exact (weight_min _ w).trans (Sheet.cap_w a.gc)
   right;rw[←db];exact (weight_min _ w).trans (Sheet.cap_w a.bc)
  exact ⟨a.gd,lead,n,a.bd,a.gc,a.bc,a.reach,res_lift gn r a.gd a.bd a.top,
   prim_rel r,qn,fun i=>pair_good (pq i),pd,fun i=>form_nz (qn i) a.gd (an i),
   fun i j ne=>pair_nz (qn i) (qn j) (fun e=>ne (sep e))⟩
end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
