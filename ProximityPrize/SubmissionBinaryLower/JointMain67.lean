import ProximityPrize.SubmissionBinaryLower.Layer67
import ProximityPrize.SubmissionBinaryLower.JointEight63
import ProximityPrize.SubmissionBinaryLower.JointLayer64
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 580000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K} {P D:ℕ} {h l p:K[X]}


/-- A rectangular interpolation with two high columns and arbitrarily many
source layers.  Their two degree ranges are disjoint. -/
theorem Frame.lowLayers67 (f:Frame S P D h l p)
    (hd:h.natDegree=D) (c k n r B:ℕ)
    (cc:max S.e.natDegree p.natDegree≤c)
    (small:k<S.U.natDegree) (gap:k+n*S.U.natDegree<D)
    (pos:0<r) (low:r≤P)
    (high:D+k+n*S.U.natDegree<(B+1)*r)
    (count:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have e0:Packed S 1 0 c (1:K[X]):=by
  refine ⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans cc),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c h:=by
  refine ⟨here S.e*C h-here p,?_,?_⟩
  ·apply (natDegree_sub_le _ _).trans
   apply le_trans _ cc
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C h).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination hJ
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree≤S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool × Fin (k+1)
 let H (i:I):K[X]:=pick 1 h i.1 * Polynomial.X^i.2.val
 let R (z:Fin (n+1) × I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have pk (z:Fin (n+1) × I):Packed S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:Packed S 1 0 c (pick 1 h z.2.1):=by unfold pick;split;exact e0;exact e1
  have p1:Packed S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:= (p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[←add_mul,Nat.add_sub_of_le (show z.1.val≤n by omega)] at u
  exact u
 have top (z:Fin (n+1) × I):(R z).natDegree≤D+k+n*S.U.natDegree:=by
  have d0:(pick (1:K[X]) h z.2.1).natDegree≤D:=by unfold pick;split;simp;exact hd.le
  have d1:(H z.2).natDegree≤D+k:=natDegree_mul_le.trans
    (Nat.add_le_add d0 (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add d1 ((Nat.add_le_add (Nat.mul_le_mul_left _ dv) le_rfl).trans ?_)
  rw[←add_mul,Nat.add_sub_of_le (show z.1.val≤n by omega)]
 have inj (u:Fin (n+1) × I→K) (ne:u≠0) :(∑ z,C (u z)*R z)≠0:=by

  let b (i:Bool) (j:Fin (n+1)):=row (fun z:Fin (k+1)=>u (j,i,z))
  let block (i:Bool):=∑j:Fin (n+1),b i j*v^j.val*S.U^(n-j.val)
  have db (i:Bool):(block i).natDegree<D:=by
   apply lt_of_le_of_lt _ gap
   apply natDegree_sum_le_of_forall_le
   intro j _
   apply natDegree_mul_le.trans
   apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
   rw[add_assoc,natDegree_pow,show (S.U^(n-j.val)).natDegree=(n-j.val)*S.U.natDegree by rw[natDegree_pow]]
   refine Nat.add_le_add (row_deg _) ((Nat.add_le_add (Nat.mul_le_mul_left _ dv) le_rfl).trans ?_)
   rw[←add_mul,Nat.add_sub_of_le (show j.val≤n by omega)]
  have kill (i:Bool) (zero:block i=0):∀j,b i j=0:=by
   refine Pole53.layers f.un f.redU n (b i) ?_ zero
   intro j div
   by_contra nz
   exact (not_le.mpr small) ((natDegree_le_of_dvd div nz).trans (row_deg _))
  intro zero
  have eq:block true+h*block false=0:=by
   rw[←zero,Fintype.sum_prod_type]
   unfold block
   rw[Finset.mul_sum,←Finset.sum_add_distrib]
   apply Finset.sum_congr rfl
   intro j _
   have pair:(∑i:I,C (u (j,i))*H i)=b true j+h*b false j:=by
    change (∑i:Bool × Fin (k+1),C (u (j,i))*H i)=_
    rw[Fintype.sum_prod_type,Fintype.sum_bool]
    simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,b,row,Finset.mul_sum]
    apply congrArg (_ + ·)
    apply Finset.sum_congr rfl
    intro i _
    ring
   rw[←mul_assoc h (b false j*v^j.val),←mul_assoc h (b false j),
    ←add_mul,←add_mul,←pair,Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  have z:block false=0:=by
   by_contra nz
   have hn:h≠0:=by intro zero;rw[zero,natDegree_zero] at hd;omega
   have deg:=natDegree_mul hn nz
   rw[eq_neg_of_add_eq_zero_right eq,natDegree_neg] at deg
   have:=db true
   omega
  rw[z,mul_zero,add_zero] at eq
  apply ne
  funext ⟨j,i,t⟩
  cases i
  ·exact row_zero _ (kill false z j) t
  exact row_zero _ (kill true eq j) t
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1) × I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using count
 obtain ⟨g,gn,dg,hg⟩:=interpolateWith S R 1 (n*S.ℓ) (c+k) r _ pk top inj (by rwa[f.len]) nc
 exact f.witness ⟨r,pos,g,gn,dg.trans_lt high,hg⟩


/-- The first rectangle leaves enough unused roots for a tall stack.
A second stack buys room for the final low order interpolation. -/
theorem Frame.upper16_67 (f:Frame S 64 32768 h l p) (hd:h.natDegree=32768)
  (sep:S.U.Separable) (lo:17248≤S.U.natDegree) (hi:S.U.natDegree≤31000):
  ∃ M:ℕ, Witness S M ∧ 320*M≤2097152+133*S.U.natDegree:=by
 have top:S.U.natDegree=max (64*S.e.natDegree+32) (64*p.natDegree):=f.top
 let c:=S.U.natDegree/64
 have cc:max S.e.natDegree p.natDegree≤c:=by unfold c;omega
 have cl:269≤c ∧ 64*c≤S.U.natDegree ∧ S.U.natDegree<64*c+64:=by unfold c;omega
 let M:=(32768+S.U.natDegree+3*c)/3
 have ini:=f.witness (f.rectCut53 hd 1 c (3*c) 3 M cc (by omega) (by omega)
    (by decide) (by decide) (by unfold M;omega) (by omega))
 let k:=49*c/43
 let N:=(32768+k+45*S.U.natDegree)/49
 have step1:=f.layer64 sep hd ini c k 45 49 N cc
   (by unfold M k;omega) (by unfold N k;omega) (by decide) (by decide)
   (by unfold N;omega) (by unfold k;omega)
 let R:=(32768+2*c+30*S.U.natDegree)/40
 have step2:=f.layer64 sep hd step1 c (2*c) 30 40 R cc
   (by unfold N k;omega) (by unfold R;omega) (by decide) (by decide)
   (by unfold R;omega) (by omega)
 let T:=(32768+9*c+4*S.U.natDegree)/9
 have last:=f.layer64 sep hd step2 c (9*c) 4 9 T cc
   (by unfold R;omega) (by unfold T;omega) (by decide) (by decide)
   (by unfold T;omega) (by omega)
 exact ⟨T,last,by unfold T;omega⟩

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet

section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open B6444Field Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
theorem joint16_67 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^4)) (ed:B.den=e^(2^4))
  (num:2^4*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  31000≤(U.natDegree:ℤ) ∨
    320*Mass (A.secondG B) U sites≤2097152+133*(U.natDegree:ℤ):=by
 intro U
 obtain ⟨S,a,f,dy,sep,dz,bound⟩:=prepareFresh64 A B 4 J e jn en gd ed num sites lowIndex4 highIndex4 32768
  (by decide) (linear_degree emb lowIndex4 5 (by decide) (by decide +kernel)) splitIndex4
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 have t:S.U.natDegree=max (64*S.e.natDegree+32) (64*a.natDegree):=f.top

 by_cases hi:31000≤S.U.natDegree
 ·left;omega
 right
 have hd:(linear emb highIndex4).natDegree=32768:=linear_degree emb highIndex4 15 (by decide) (by decide +kernel)
 by_cases wide:17248≤S.U.natDegree
 ·obtain ⟨M,hM,price⟩:=f.upper16_67 hd sep wide (by omega)
  have:=bound M hM
  omega
 let c:=S.U.natDegree/64
 let M:=(32768+5*c+2*S.U.natDegree)/5
 by_cases mid:15776≤S.U.natDegree
 ·have cut:=f.first67 mid (by omega) (5*c) 2 c 5 M
    (by unfold c;omega) rfl (by unfold c;omega) (by unfold c;omega)
    (by unfold M;omega) (by decide) (by decide) (by unfold M;omega) (by omega)
  have pay:=bound _ cut
  unfold M c at pay
  omega
 have cut:=f.lowLayers67 hd c (5*c) 2 5 M
   (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
   (by decide) (by decide) (by unfold M;omega) (by omega)
 have pay:=bound _ cut
 unfold M c at pay
 omega
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end
