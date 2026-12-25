import ProximityPrize.SubmissionBinaryLower.QuadraticElim65
set_option Elab.async false
set_option maxHeartbeats 5400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)

open B6444Field
open Tools65
local notation "φ" => (algebraMap BF64 K)
variable {S:Source K} {p:K[X]} {M:ℕ}
theorem clearRows65 (f:Frame S 128 16384 (linear φ high5) Tools65.l p)
 (cc:max S.e.natDegree p.natDegree≤65) (big:1000≤M) (no:¬Witness S M) (high:325<S.U.natDegree)
 (A B W:Fin 3→K[X]) (da:∀i,(A i).natDegree≤325) (db:∀i,(B i).natDegree≤325)
 (eq:∀i,W i=A i+linear φ high5*B i)
 (sum:(∑i:Fin 3,W i*(S.e^S.ℓ)^i.val*S.U^(2-i.val))=0):
 (∀i,A i=0) ∧ (∀i,B i=0):=by
 have rel:link (A 2) (A 1) (A 0) (B 2) (B 1) (B 0) (S.e^S.ℓ) S.U:=by
  simp only [Fin.sum_univ_three,eq,Fin.val_zero,Fin.val_one,Fin.val_two,pow_zero,pow_one,mul_one,Nat.sub_zero,Nat.sub_self] at sum
  unfold link
  rw[←sum]
  ring
 obtain ⟨b2,b1,b0⟩:=clearB f cc big no (da 2) (da 1) (da 0) (db 2) (db 1) (db 0) rel
 have z:∀i,B i=0:=by intro i;fin_cases i;exact b0;exact b1;exact b2
 simp only [z,mul_zero,add_zero] at eq
 simp only [eq] at sum
 refine ⟨Pole53.layers f.un f.redU 2 A ?_ sum,z⟩
 intro i hi
 by_contra hn
 have:=natDegree_le_of_dvd hi hn
 have:=da i
 omega

theorem Frame.quadratic65 (f:Frame S 128 16384 (linear φ high5) Tools65.l p)
    (hd:(linear φ high5).natDegree=16384)
    (cc:max S.e.natDegree p.natDegree≤65) (large:325<S.U.natDegree)
    (big:1000≤M) (high:16384+325+2*S.U.natDegree<(M+1)*5):Witness S M:=by
 let h:=linear φ high5
 let D:=16384
 let k:=325
 let c:=65
 let n:=2
 let r:=5
 have count:(c+k+1)*r<(n+1)*(2*(k+1)):=by decide +kernel
 by_contra no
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
  let W (j:Fin (n+1)):=∑i:I,C (u (j,i))*H i
  let B0 (j:Fin (n+1)) (i:Bool):=row (fun z:Fin (k+1)=>u (j,i,z))
  have eq (j:Fin (n+1)):W j=B0 j true+h*B0 j false:=by
   change (∑i:Bool × Fin (k+1),C (u (j,i))*H i)=_
   rw[Fintype.sum_prod_type,Fintype.sum_bool]
   simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,B0,row,Finset.mul_sum]
   apply congrArg (_ + ·)
   apply Finset.sum_congr rfl
   intro i _
   ring
  intro zero
  have u0:(∑j:Fin (n+1),W j*v^j.val*S.U^(n-j.val))=0:=by
   rw[←zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  obtain ⟨a,b⟩:=clearRows65 f cc big no large (fun j=>B0 j true) (fun j=>B0 j false) W
   (fun _=>row_deg _) (fun _=>row_deg _) eq u0
  apply ne
  funext ⟨j,i,z⟩
  cases i
  ·exact row_zero _ (b j) z
  exact row_zero _ (a j) z
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1) × I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using count
 obtain ⟨g,gn,dg,hg⟩:=interpolateWith S R 1 (n*S.ℓ) (c+k) r _ pk top inj (by rw[f.len];decide +kernel) nc
 exact no (f.witness ⟨r,by decide +kernel,g,gn,dg.trans_lt high,hg⟩)

theorem Frame.improve65 (f:Frame S 128 16384 (linear φ high5) Tools65.l p)
    (hd:(linear φ high5).natDegree=16384) (sep:S.U.Separable) (low:7168<S.U.natDegree)
    (high:S.U.natDegree≤8384):∃b, Witness S b ∧ 20*b≤11*S.U.natDegree:=by
 have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have cc:max S.e.natDegree p.natDegree≤65:=by omega
 let M:=(16384+325+2*S.U.natDegree)/5
 have u0:=f.quadratic65 hd cc (by omega) (M:=M) (by unfold M;omega) (by unfold M;omega)
 let B0:=(16384+600+73*S.U.natDegree)/128
 have u1:=f.layer64 sep hd u0 65 600 73 128 B0 cc
  (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
  (by unfold B0;omega) (by decide)
 let B1:=(16384+2050+67*S.U.natDegree)/128
 have u2:=f.layer64 sep hd u1 65 2050 67 128 B1 cc
  (by unfold B0;omega) (by unfold B1;omega) (by decide) (by decide)
  (by unfold B1;omega) (by decide)
 exact ⟨B1,u2,by unfold B1;omega⟩
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
