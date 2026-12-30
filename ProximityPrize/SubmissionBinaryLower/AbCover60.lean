import ProximityPrize.SubmissionBinaryLower.GroupOfFourthAbFibre47
set_option Elab.async false
set_option linter.all false
section UnitAbCover60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
namespace Yx
variable {S:Ra D} (f:Yx S)
section
variable {F:Type*} [Field F] [CharP F 2] (i:K→+*F) (x:F)
noncomputable def ueZ (D:Mt):=Finset.univ.filter fun j=>3<=D.k j
theorem urk:(loc (ueZ D)).natDegree=D.n3:=by
 unfold ueZ Mt.n3
 exact AXZ (Finset.univ.filter fun j:I=>3<=D.k j)
omit [CharP F 2] in
theorem ukH (h:0<v4 i x (loc (ueZ D))):
  v4 i x LY=1/\v4 i x (loc (ueZ D))=1:=by
 have dvd:loc (ueZ D)∣LY:=by
  rw[IEK]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
 have:=Asa i x ARA dvd
 have:=BXR i x
 omega
theorem SUF (y:K):
  op (D.gj 2) f.κ (LY*(D.gj 1*(S.R+delta S*C y)^2+
   (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2))=
    loc (ueL S)^4*f.E:=by
 rw[<-f.oe]
 unfold BMH
 change _=op _ _ (LY*(D.gj 1*S.R^2+D.gj 0*(delta S)^2))
 rw[show LY*(D.gj 1*(S.R+delta S*C y)^2+
     (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2)=
    LY*(D.gj 1*S.R^2+D.gj 0*(delta S)^2)+(f.Δ*C y)^4*(D.gj 2*LY) by
      rw[add_pow_char _ _ 2,<-f.dd]
      linear_combination LY*D.gj 1*(C y)^2*f.Δ^4*CharTwo.two_eq_zero (R:=K[X]),
   op_add,ukk _ _ _ _ (ufG _) (uku _),
   Cyi _ _ _ f.mh,mul_zero,add_zero]
include f in
theorem Jt3 (j:I) (hj:x=i (BinaryIRSProfile.domain j)) (jk:3<=D.k j):
  At4 i x (S.R+delta S*C (D.y j)) (v4 i x (loc (ueL S)))/\
  At4 i x (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0) 5/\
  3<=v4 i x (D.gj 1)/\1<=v4 i x (D.gj 2):=by
 let ℓ:=X-C (BinaryIRSProfile.domain j)
 have ln:ℓ≠0:=X_sub_C_ne_zero _
 have lt:0<v4 i x ℓ:=by
  apply (BJ3 i x ln).mpr
  rw[hj,CMx];simp[ℓ]
 have div (n:ℕ) (g:K[X]) (d:ℓ^n∣g):At4 i x g (n:ℤ):=by
  intro gn
  have:=Asa i x gn d
  rw[AJp i x ln] at this
  exact (le_mul_of_one_le_right (Int.natCast_nonneg n) lt).trans this
 have bn:D.gj 1≠0:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
  rw[f.mm];exact mul_ne_zero ARA f.m0)
 refine ⟨?_,div 5 _ ((pow_dvd_pow _ (by omega:5<=2*D.k j-1)).trans (DoB D j)),
   div 3 _ ((pow_dvd_pow _ (by omega:3<=2*D.k j-3)).trans
    (ujA.ul2 (D:=D) j)) bn,
   div 1 _ ((pow_dvd_pow _ (by omega:1<=2*D.k j-5)).trans (D.utB j)) D.ucc⟩
 intro nz
 by_cases hg:0<v4 i x (loc (ueL S))
 case neg=>have:=vnn i x (S.R+delta S*C (D.y j));omega
 obtain ⟨k,hk,hx⟩:=Bwa i x hg
 have kj:k=j:=BinaryIRSProfile.domain.injective (i.injective (hx.symm.trans hj))
 subst k
 have val:=uvu S (Finset.mem_filter.mp hk).1
 have y:0<v4 i x (S.R+delta S*C (D.y j)):=by
  apply (BJ3 i x nz).mpr
  rw[hj,CMx,eval_add,eval_mul,eval_C,val]
  simp[delta,CharTwo.add_self_eq_zero]
 have:=BXR i x
 have:=CC7 i x S
 have:=vnn i x (loc (low D))
 have:=vnn i x (loc (off S))
 omega
theorem u9E (h:0<v4 i x (loc (ueZ D))):
  1<=v4 i x (D.gj 2)/\3<=v4 i x (D.gj 1)/\
  2*v4 i x (D.gj 2)-1+min (v4 i x (D.gj 1)+2*v4 i x (loc (ueL S)))
   (5+2*v4 i x (delta S))<=4*v4 i x (loc (ueL S))+v4 i x f.E:=by
 obtain ⟨j,hj,hx⟩:=Bwa i x h
 obtain ⟨r,c,b,a⟩:=f.Jt3 i x j hx (Finset.mem_filter.mp hj).2
 refine ⟨a,b,?_⟩
 let J:=LY*(D.gj 1*(S.R+delta S*C (D.y j))^2+
   (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0)*(delta S)^2)
 have he:op (D.gj 2) f.κ J=loc (ueL S)^4*f.E:=f.SUF (D.y j)
 have hn:op (D.gj 2) f.κ J ≠0:=by
  rw[he];exact mul_ne_zero (pow_ne_zero _ (udS _)) f.en
 have jn:J≠0:=by intro z;simp[z,op] at hn
 have b2:=(a4 i x (D.gj 1)).mul (r.pow 2)
 have c2:=c.mul ((a4 i x (delta S)).pow 2)
 have jv:=((a4 i x LY).mul ((b2.weaken (min_le_left _ _)).add (c2.weaken (min_le_right _ _)))) jn
 have ov:=vop i x (D.gj 2) f.κ J hn
 rw[he,AEW i x (pow_ne_zero _ (udS _)) f.en,AJp i x (udS _)] at ov
 have:=ukH i x h
 unfold J at ov
 norm_num at jv ov
 omega
theorem IEk (p:AUq f) (h:0<v4 i x (loc (ueZ D))):
  3+v4 i x (loc (off S))<=v4 i x f.E/\
  (v4 i x f.E=3->v4 i x (delta S)<=4/\3<=v4 i x p.n):=by
 obtain ⟨av,bv,ov⟩:=f.u9E i x h
 have vn:=(ukH i x h).1
 have l:=vnn i x (loc (low D))
 have o:=vnn i x (loc (off S))
 have g:=vnn i x (loc (ueL S))
 have hs:=CC7 i x S
 have d:=vnn i x (delta S)
 have ta:=DUa i x (pow_ne_zero 4 p.an)
  (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) f.en)
  (mul_ne_zero ARA (pow_ne_zero _ p.bn)) p.a4
 rw[AJp i x p.an,AEW i x (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) f.en,
   AEW i x (C_ne_zero.mpr f.mn) D.ucc,DFJ,AEW i x ARA (pow_ne_zero _ p.bn),AJp i x p.bn] at ta
 norm_num at ta
 constructor
 .omega
 intro eq
 have bn:D.gj 1≠0:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
  rw[f.mm];exact mul_ne_zero ARA f.m0)
 have me:=congrArg (v4 i x) p.meb
 rw[AEW i x (mul_ne_zero (mul_ne_zero ARA f.en) bn) (pow_ne_zero _ (udS _)),
   AEW i x (mul_ne_zero ARA f.en) bn,AEW i x ARA f.en,AJp i x (udS _),
   AJp i x (mul_ne_zero ARA p.nn),AEW i x ARA p.nn] at me
 have qe:=congrArg (v4 i x) p.qh
 rw[Q,AEW i x (mul_ne_zero f.qn (udS _)) f.en,AEW i x f.qn (udS _),
    AEW i x p.nn (pow_ne_zero _ p.an),AJp i x p.an] at qe
 have dv:=Asa i x f.qn (show f.Δ∣f.q from ⟨_,f.qd⟩)
 have de:=f.vΔ i x
 norm_num at me qe
 omega
end
section
open Wz
variable {F:Type*} [Field F] [CharP F 2] (i:K→+*F) (x:F)
omit [CharP F 2] in
theorem D9F (h:0<v4 i x (loc (ueZ D))):v4 i x (loc (low D))=0:=by
 obtain ⟨j,hj,hx⟩:=Bwa i x h
 have:=vnn i x (loc (low D))
 by_contra! ne
 obtain ⟨w,hw,hwx⟩:=Bwa i x (show 0<v4 i x (loc (low D)) by omega)
 have eq:w=j:=BinaryIRSProfile.domain.injective (i.injective (hwx.symm.trans hx))
 subst w
 exact (not_lt.mpr (le_trans (by decide:(2:ℕ)<=3) (Finset.mem_filter.mp hj).2))
  (Finset.mem_filter.mp hw).2
include f in
theorem OoZ (h:0<v4 i x (loc (ueZ D))):
  v4 i x f.Δ+2<=v4 i x f.q:=by
 obtain ⟨j,hj,hx⟩:=Bwa i x h
 have hk:3<=D.k j:=(Finset.mem_filter.mp hj).2
 obtain ⟨av,bv,_⟩:=f.u9E i x h
 let π:=X-C (BinaryIRSProfile.domain j)
 have pn:π≠0:=X_sub_C_ne_zero _
 have pv:0<v4 i x π:=by
  apply (BJ3 i x pn).mpr
  rw[hx,CMx];simp[π]
 have div (n:ℕ) (g:K[X]) (d:π^n∣g):At4 i x g (n:ℤ):=by
  intro gn
  have v:=Asa i x gn d
  rw[AJp i x pn] at v
  exact (le_mul_of_one_le_right (Int.natCast_nonneg n) pv).trans v
 have e1:At4 i x (Mi D 1+C (D.y j)*(D.gj 1).derivative) 4:=by
  have h1:π^4∣(D.AlS (D.y j) 1).comp (X^2):=(u03 _ _ 2).mpr
    ((pow_dvd_pow _ (show 2<=D.k j-(1:Fin 3).val by norm_num;omega)).trans (D.upQ j 1).1)
  apply div 4
  simpa [AlS,Bsh,Mi,ulj] using h1
 have e2:At4 i x (Mi D 2+C (D.y j)*(D.gj 2).derivative) 2:=by
  have h2:π^2∣(D.AlS (D.y j) 2).comp (X^2):=(u03 _ _ 1).mpr
    ((pow_dvd_pow _ (show 1<=D.k j-(2:Fin 3).val by norm_num;omega)).trans (D.upQ j 2).1)
  apply div 2
  simpa [AlS,Bsh,Mi,ulj] using h2
 have der:At4 i x (D.gj 2*D.gj 1).derivative 4:=by
  rw[<-f.q2]
  have hn:(D.gj 2*D.gj 1).derivative≠0:=by rw[<-f.q2];exact pow_ne_zero _ f.qn
  have hh:=((a4 i x (D.gj 2)).mul (a4 i x (D.gj 1))).deriv hn
  rw[<-f.q2,AJp i x f.qn] at hh
  intro _
  rw[AJp i x f.qn]
  norm_num at hh ⊢
  omega
 have eq:f.q^2*S.R=delta S*(D.gj 2*Mi D 1+D.gj 1*Mi D 2):=by
  have h1:=uk2 S 1
  have h2:=uk2 S 2
  rw[derivative_mul] at h1 h2
  rw[f.q2,derivative_mul];unfold delta Mi
  linear_combination D.gj 2*h1+D.gj 1*h2-CharTwo.two_eq_zero (R:=K[X])*D.gj 2*D.gj 1*S.R.derivative
 by_cases d:0<v4 i x (delta S)
 .obtain ⟨rn,rp⟩:=D1u i x S d
  have ar:=((a4 i x (D.gj 2)).mul e1).weaken (show (4:ℤ)<=_ by omega)
  have br:=((a4 i x (D.gj 1)).mul e2).weaken (show (4:ℤ)<=_ by omega)
  have cr:=((jA i x (C (D.y j))).mul der).weaken (show (4:ℤ)<=0+4 by decide)
  have ab:At4 i x (D.gj 2*Mi D 1+D.gj 1*Mi D 2) 4:=by
   have UZ:=(ar.add br).add cr
   rwa[derivative_mul,show _+_+_=D.gj 2*Mi D 1+D.gj 1*Mi D 2 from
    (show D.gj 2*(Mi D 1+C (D.y j)*(D.gj 1).derivative)+D.gj 1*(Mi D 2+C (D.y j)*(D.gj 2).derivative)+C (D.y j)*((D.gj 2).derivative*D.gj 1+D.gj 2*(D.gj 1).derivative)=_ by
     linear_combination CharTwo.two_eq_zero (R:=K[X])*C (D.y j)*(D.gj 2*(D.gj 1).derivative+D.gj 1*(D.gj 2).derivative))] at UZ
  have v:=(a4 i x (delta S)).mul ab
  rw[<-eq] at v
  have w:=v (mul_ne_zero (pow_ne_zero _ f.qn) rn)
  rw[AEW i x (pow_ne_zero _ f.qn) rn,AJp i x f.qn] at w
  have:=f.vΔ i x
  norm_num at w
  omega
 have qq:=congrArg (v4 i x) f.q2
 rw[AJp i x f.qn] at qq
 have n:(D.gj 2*D.gj 1).derivative≠0:=by rw[<-f.q2];exact pow_ne_zero _ f.qn
 have v:=((a4 i x (D.gj 2)).mul (a4 i x (D.gj 1))).deriv n
 have:=f.vΔ i x
 norm_num only [Nat.cast_ofNat] at qq
 omega
include f in
theorem Msf (h:0<v4 i x (loc (ueZ D))):
  v4 i x f.Δ+1<=v4 i x f.q:=by
 obtain ⟨j,hj,hx⟩:=Bwa i x h
 have hk:3<=D.k j:=(Finset.mem_filter.mp hj).2
 obtain ⟨av,bv,_⟩:=f.u9E i x h
 let π:=X-C (BinaryIRSProfile.domain j)
 have pn:π≠0:=X_sub_C_ne_zero _
 have pv:0<v4 i x π:=by
  apply (BJ3 i x pn).mpr
  rw[hx,CMx];simp[π]
 have dv:π^2∣Mi D 1+(D.gj 1*C (D.y j)).derivative:=
  (Jo6 D j (by omega) (C (D.y j)) (by simp)).2.1
 have u:At4 i x (Mi D 1+(D.gj 1*C (D.y j)).derivative) 2:=by
  intro n
  have:=Asa i x n dv
  rw[AJp i x pn] at this
  norm_num only [Nat.cast_ofNat] at this
  omega
 have m1:At4 i x (Mi D 1) 2:=by
  have a:=((a4 i x (D.gj 1)).mul (jA i x (C (D.y j)))).deriv
  have p:=u.add (a.weaken (by omega))
  rw[add_assoc,CharTwo.add_self_eq_zero,add_zero] at p
  exact p
 have eq:f.q^2*S.R=delta S*(D.gj 2*Mi D 1+D.gj 1*Mi D 2):=by
  have h1:=uk2 S 1
  have h2:=uk2 S 2
  rw[derivative_mul] at h1 h2
  rw[f.q2,derivative_mul];unfold delta Mi
  linear_combination D.gj 2*h1+D.gj 1*h2-CharTwo.two_eq_zero (R:=K[X])*D.gj 2*D.gj 1*S.R.derivative
 by_cases d:0<v4 i x (delta S)
 .obtain ⟨rn,rp⟩:=D1u i x S d
  have ar:=((a4 i x (D.gj 2)).mul m1).weaken (show (3:ℤ)<=_ by omega)
  have br:=((a4 i x (D.gj 1)).mul (jA i x (Mi D 2))).weaken (show (3:ℤ)<=_ by omega)
  have v:=(a4 i x (delta S)).mul (ar.add br)
  rw[<-eq] at v
  have w:=v (mul_ne_zero (pow_ne_zero _ f.qn) rn)
  rw[AEW i x (pow_ne_zero _ f.qn) rn,AJp i x f.qn] at w
  have:=f.vΔ i x
  norm_num at w
  omega
 have qq:=congrArg (v4 i x) f.q2
 rw[AJp i x f.qn] at qq
 have n:(D.gj 2*D.gj 1).derivative≠0:=by rw[<-f.q2];exact pow_ne_zero _ f.qn
 have v:=((a4 i x (D.gj 2)).mul (a4 i x (D.gj 1))).deriv n
 have:=f.vΔ i x
 norm_num only [Nat.cast_ofNat] at qq
 omega
end
end Yx
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
set_option maxHeartbeats 1550000
namespace Wz
open Matrix
variable {S:Finset K} {q:ℕ} (f:Wz S q)
noncomputable section
namespace udK
variable {f} {s:f.udK}
theorem RrA (M:Matrix (Fin 4) (Fin 4) K[X]) (k:Fin 4 ->K[X])
 (d B T:K[X])
 (d0:∀i,d∣M i 0) (d1:∀i,d∣M i 1)
 (a0:∀i,T∣M i 0) (a1:∀i,T∣M i 1)
 (b2:∀i,B∣M i 2) (b3:∀i,B∣M i 3)
 (t3:∀i,T^2∣M i 3) (j:Fin 4):
 B*T^2*(if j.val<2 then d else 1)∣M.cramer k j:=by
 rw[Matrix.cramer_apply,Matrix.det_apply']
 apply Finset.dvd_sum
 intro σ _
 apply dvd_mul_of_dvd_right
 rw[Fin.prod_univ_four]
 fin_cases j<;>norm_num[Matrix.updateCol_ne,Matrix.updateCol_self]
 .rw[show B*T^2*d=d*B*T^2 by ring]
  exact mul_dvd_mul (mul_dvd_mul (dvd_mul_of_dvd_right (d1 _) _) (b2 _)) (t3 _)
 .rw[show B*T^2*d=d*B*T^2 by ring]
  exact mul_dvd_mul (mul_dvd_mul (dvd_mul_of_dvd_left (d0 _) _) (b2 _)) (t3 _)
 .rw[mul_comm B,sq]
  exact mul_dvd_mul (dvd_mul_of_dvd_left (mul_dvd_mul (a0 _) (a1 _)) _) (b3 _)
 .rw[mul_comm B,sq]
  exact dvd_mul_of_dvd_left (mul_dvd_mul (mul_dvd_mul (a0 _) (a1 _)) (b2 _)) _
theorem Rth (s:f.udK) (pr:s.Prim) {d:K[X]} (de:d∣s.D) (du:∀ i,d∣s.u i)
 (M:Matrix (Fin 4) (Fin 4) K[X]) (B T:K[X])
 (rows:∀i,∃z∈S,M i=f.row z/\d∣f.a z/\B∣f.b z/\T∣f.a z/\T^2∣f.b z):
 s.D*d*(B*T^2)∣M.det:=by
 choose z hz e using rows
 have d0 (i:Fin 4):d∣M i 0:=by rw[(e i).1];exact (e i).2.1
 have d1 (i:Fin 4):d∣M i 1:=by rw[(e i).1];exact dvd_mul_of_dvd_right (e i).2.1 (C ((z i)^q)^4)
 have a0 (i:Fin 4):T∣M i 0:=by rw[(e i).1];exact (e i).2.2.2.1
 have a1 (i:Fin 4):T∣M i 1:=by rw[(e i).1];exact dvd_mul_of_dvd_right (e i).2.2.2.1 (C ((z i)^q)^4)
 have b2 (i:Fin 4):B∣M i 2:=by rw[(e i).1];exact (e i).2.2.1
 have b3 (i:Fin 4):B∣M i 3:=by rw[(e i).1];exact dvd_mul_of_dvd_right (e i).2.2.1 (C ((z i)^q)^2)
 have t3 (i:Fin 4):T^2∣M i 3:=by rw[(e i).1];exact dvd_mul_of_dvd_right (e i).2.2.2.2 (C ((z i)^q)^2)
 have mb:B*T^2∣M.det:=by rw[mul_comm];exact Om5 M T B a0 a1 b2 b3
 obtain ⟨E,me⟩:=mb
 by_cases n:B*T^2=0
 .simp[me,n]
 choose k sol using fun i=>show s.D∣M i ⬝ᵥ s.C6q by rw[(e i).1];exact s.LIu _ (hz i)
 have div (j:Fin 4):s.D*(if j.val<2 then d else 1)∣E*s.C6q j:=by
  obtain ⟨x,xe⟩:=RrA M k d B T d0 d1 a0 a1 b2 b3 t3 j
  have eq:=u1r M k s.C6q s.D sol j
  rw[me,xe] at eq
  refine ⟨x,?_⟩
  apply mul_left_cancel₀ n
  linear_combination eq
 have v:s.D*d∣E:=by
  apply s.Jjn pr de du
  .intro j;fin_cases j
   .simpa [C6q] using div 2
   .simpa [C6q] using div 3
  .intro j;fin_cases j
   .exact div 0
   .exact div 1
 rw[me,mul_comm (s.D*d)]
 exact mul_dvd_mul_left _ v
namespace AXl
open ucb
variable {r:f.ARE} {g:s.AXl} {p:Aga (s:=s) r}
theorem Ars.uDyw {z:K} (y:Ars g p z):
 loc (Yx.ueZ y.D)∣f.a z/\loc (Yx.ueZ y.D)^2∣f.b z:=by
 let i:=algebraMap K (AlgebraicClosure K)
 have u (x:AlgebraicClosure K):
  v4 i x (loc (Yx.ueZ y.D))<=v4 i x (f.a z)/\
  v4 i x (loc (Yx.ueZ y.D)^2)<=v4 i x (f.b z):=by
  rw[AJp i x (udS _)]
  by_cases h:0<v4 i x (loc (Yx.ueZ y.D))
  .obtain ⟨a,b,_⟩:=y.w.u9E i x h
   rw[<-y.b,AEW i x f.hn y.Bsc] at b
   rw[<-y.a] at a
   have l:=congrArg (v4 i x) r.hl
   rw[AEW i x f.hn (Ars.low (r:=r))] at l
   have:=vnn i x r.l
   have:=Yx.ukH i x h
   omega
  have:=vnn i x (f.a z)
  have:=vnn i x (f.b z)
  omega
 exact ⟨utX i (udS _) (fun x _=>(u x).1),
  utX i (pow_ne_zero _ (udS _)) (fun x _=>(u x).2)⟩
end AXl
end udK
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitAbCover60
