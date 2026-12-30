import ProximityPrize.SubmissionBinaryLower.GroupOfFourthAbFibre47
set_option Elab.async false
set_option linter.all false
section UnitAbCover60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
namespace Twin
variable {S:ubh D}(f:Twin S)
section
variable {F:Type*} [Field F] [CharP F 2](i:K→+*F)(x:F)
noncomputable def ueZ (D:ubN):=Finset.univ.filter fun j=> 3<= D.k j
lemma urk:(loc (ueZ D)).natDegree=D.n3:=by
 unfold ueZ ubN.n3;exact loc_deg (Finset.univ.filter fun j:I=> 3<= D.k j)
omit [CharP F 2] in
lemma ukH (h:0< v4 i x (loc (ueZ D))):
  v4 i x Ndom=1/\v4 i x (loc (ueZ D))=1:=by
 have a:loc (ueZ D)∣Ndom:=by
  rw[uAXz];exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
 have:=vdvd i x ndomN a;have:=vnode i x;omega
lemma uCci (y:K):
  op (D.gj 2) f.κ (Ndom*(D.gj 1*(S.R+delta S*C y)^2+
   (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2)) =
    loc (ueL S)^4*f.E:=by
 rw[<-f.oe];unfold OpSite;change _=op _ _ (Ndom*(D.gj 1*S.R^2+D.gj 0*(delta S)^2))
 rw[show Ndom*(D.gj 1*(S.R+delta S*C y)^2+
     (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2) =
    Ndom*(D.gj 1*S.R^2+D.gj 0*(delta S)^2)+(f.Δ*C y)^4*(D.gj 2*Ndom) by
      rw[add_pow_char _ _ 2,<-f.dd];linear_combination Ndom*D.gj 1*(C y)^2*f.Δ^4*CharTwo.two_eq_zero (R:=K[X]),
   op_add,ukk _ _ _ _ (ufG _) (uku _),
   op_aM _ _ _ f.mh,mul_zero,add_zero]
include f in
lemma uD0e (j:I)(b:x=i (BinaryIRSProfile.domain j))(o:3<= D.k j):
  At4 i x (S.R+delta S*C (D.y j)) (v4 i x (loc (ueL S))) /\
  At4 i x (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0) 5 /\
  3<= v4 i x (D.gj 1)/\1<= v4 i x (D.gj 2):=by
 let ℓ:=X-C (BinaryIRSProfile.domain j);have c:ℓ≠0:=X_sub_C_ne_zero _
 have lt:0<v4 i x ℓ:=by
  apply (vroot i x c).mpr;rw[b,veval];simp[ℓ]
 have a (n:ℕ) (g:K[X]) (d:ℓ^n∣g):At4 i x g (n:ℤ):=by
  intro h;have:=vdvd i x h d;rw[vpow i x c] at this;exact (le_mul_of_one_le_right (Int.natCast_nonneg n) lt).trans this
 have e:D.gj 1≠0:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
  rw[f.mm];exact mul_ne_zero ndomN f.m0)
 refine ⟨?_,a 5 _ ((pow_dvd_pow _ (by omega:5<=2*D.k j-1)).trans (recv47 D j)),
   a 3 _ ((pow_dvd_pow _ (by omega:3<=2*D.k j-3)).trans
    (ujA.ul2 (D:=D) j)) e,
   a 1 _ ((pow_dvd_pow _ (by omega:1<=2*D.k j-5)).trans (D.utB j)) D.ucc⟩
 intro m
 by_cases l:0< v4 i x (loc (ueL S))
 case neg=> have:=vnn i x (S.R+delta S*C (D.y j));omega
 obtain ⟨k,hk,hx⟩:=vloc i x l;have p:k=j:=BinaryIRSProfile.domain.injective (i.injective (hx.symm.trans b));subst k;have val:=uvu S (Finset.mem_filter.mp hk).1
 have y:0< v4 i x (S.R+delta S*C (D.y j)):=by
  apply (vroot i x m).mpr;rw[b,veval,eval_add,eval_mul,eval_C,val];simp[delta,CharTwo.add_self_eq_zero]
 have:=vnode i x;have:=vsplit i x S;have:=vnn i x (loc (low D));have:=vnn i x (loc (off S));omega
lemma u9E (h:0< v4 i x (loc (ueZ D))):
  1<= v4 i x (D.gj 2)/\3<= v4 i x (D.gj 1) /\
  2*v4 i x (D.gj 2)-1+min (v4 i x (D.gj 1)+2*v4 i x (loc (ueL S)))
   (5+2*v4 i x (delta S))<=4*v4 i x (loc (ueL S))+v4 i x f.E:=by
 obtain ⟨j,hj,hx⟩:=vloc i x h;obtain ⟨r,c,b,a⟩:=f.uD0e i x j hx (Finset.mem_filter.mp hj).2;refine ⟨a,b,?_⟩
 let J:=Ndom*(D.gj 1*(S.R+delta S*C (D.y j))^2+
   (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0)*(delta S)^2)
 have he:op (D.gj 2) f.κ J=loc (ueL S)^4*f.E:=f.uCci (D.y j)
 have e:op (D.gj 2) f.κ J ≠0:=by
  rw[he];exact mul_ne_zero (pow_ne_zero _ (udS _)) f.en
 have l:J≠0:=by intro z;simp[z,op] at e
 have g:=(a4 i x (D.gj 1)).mul (r.pow 2);have k:=c.mul ((a4 i x (delta S)).pow 2);have m:=((a4 i x Ndom).mul ((g.weaken (min_le_left _ _)).add (k.weaken (min_le_right _ _)))) l;have d:=vop i x (D.gj 2) f.κ J e;rw[he,vmul i x (pow_ne_zero _ (udS _)) f.en,vpow i x (udS _)] at d;have:=ukH i x h;unfold J at d;norm_num at m d;omega
lemma uAkg (p:Cool f)(h:0< v4 i x (loc (ueZ D))):
  3+v4 i x (loc (off S))<= v4 i x f.E /\
  (v4 i x f.E=3->v4 i x (delta S)<=4/\3<= v4 i x p.n):=by
 obtain ⟨av,bv,ov⟩:=f.u9E i x h;have j:=(ukH i x h).1;have l:=vnn i x (loc (low D));have o:=vnn i x (loc (off S));have g:=vnn i x (loc (ueL S));have e:=vsplit i x S;have d:=vnn i x (delta S)
 have ta:=vtri i x (pow_ne_zero 4 p.an)
  (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) f.en)
  (mul_ne_zero ndomN (pow_ne_zero _ p.bn)) p.a4
 rw[vpow i x p.an,vmul i x (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) f.en,
   vmul i x (C_ne_zero.mpr f.mn) D.ucc,vconst,vmul i x ndomN (pow_ne_zero _ p.bn),vpow i x p.bn] at ta
 norm_num at ta;constructor
 .omega
 intro c
 have bn:D.gj 1≠0:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
  rw[f.mm];exact mul_ne_zero ndomN f.m0)
 have me:=congrArg (v4 i x) p.meb
 rw[vmul i x (mul_ne_zero (mul_ne_zero ndomN f.en) bn) (pow_ne_zero _ (udS _)),
   vmul i x (mul_ne_zero ndomN f.en) bn,vmul i x ndomN f.en,vpow i x (udS _),
   vpow i x (mul_ne_zero ndomN p.nn),vmul i x ndomN p.nn] at me
 have a:=congrArg (v4 i x) p.qh
 rw[Q,vmul i x (mul_ne_zero f.qn (udS _)) f.en,vmul i x f.qn (udS _),
    vmul i x p.nn (pow_ne_zero _ p.an),vpow i x p.an] at a
 have b:=vdvd i x f.qn (show f.Δ∣f.q from ⟨_,f.qd⟩);have de:=f.vΔ i x;norm_num at me a;omega
end
section
open ubr
variable {F:Type*} [Field F] [CharP F 2](i:K →+* F)(x:F)
omit [CharP F 2] in
lemma uAiL (h:0< v4 i x (loc (ueZ D))):v4 i x (loc (low D))=0:=by
 obtain ⟨j,hj,hx⟩:=vloc i x h;have:=vnn i x (loc (low D))
 by_contra! ne
 obtain ⟨w,hw,hwx⟩:=vloc i x (show 0< v4 i x (loc (low D)) by omega)
 have a:w=j:=BinaryIRSProfile.domain.injective (i.injective (hwx.symm.trans hx));subst w
 exact (not_lt.mpr (le_trans (by decide:(2:ℕ)<=3) (Finset.mem_filter.mp hj).2))
  (Finset.mem_filter.mp hw).2
include f in
lemma qextra77 (h:0< v4 i x (loc (ueZ D))):
  v4 i x f.Δ+2<=v4 i x f.q:=by
 obtain ⟨j,hj,hx⟩:=vloc i x h;have hk:3<=D.k j:=(Finset.mem_filter.mp hj).2;obtain ⟨av,bv,_⟩:=f.u9E i x h;let π:=X-C (BinaryIRSProfile.domain j);have c:π≠0:=X_sub_C_ne_zero _
 have pv:0<v4 i x π:=by
  apply (vroot i x c).mpr;rw[hx,veval];simp[π]
 have a (n:ℕ) (g:K[X]) (d:π^n∣g):At4 i x g (n:ℤ):=by
  intro z;have v:=vdvd i x z d;rw[vpow i x c] at v;exact (le_mul_of_one_le_right (Int.natCast_nonneg n) pv).trans v
 have r:At4 i x (Mi D 1+C (D.y j)*(D.gj 1).derivative) 4:=by
  have h1:π^4∣(D.A0sh (D.y j) 1).comp (X^2):=(u03 _ _ 2).mpr
    ((pow_dvd_pow _ (show 2<=D.k j-(1:Fin 3).val by norm_num;omega)).trans (D.upQ j 1).1)
  apply a 4;simpa [A0sh,Bsh,Mi,ulj] using h1
 have s:At4 i x (Mi D 2+C (D.y j)*(D.gj 2).derivative) 2:=by
  have h2:π^2∣(D.A0sh (D.y j) 2).comp (X^2):=(u03 _ _ 1).mpr
    ((pow_dvd_pow _ (show 1<=D.k j-(2:Fin 3).val by norm_num;omega)).trans (D.upQ j 2).1)
  apply a 2;simpa [A0sh,Bsh,Mi,ulj] using h2
 have der:At4 i x (D.gj 2*D.gj 1).derivative 4:=by
  rw[<-f.q2];have hn:(D.gj 2*D.gj 1).derivative≠0:=by rw[<-f.q2];exact pow_ne_zero _ f.qn
  have b:=((a4 i x (D.gj 2)).mul (a4 i x (D.gj 1))).deriv hn;rw[<-f.q2,vpow i x f.qn] at b;intro _;rw[vpow i x f.qn];norm_num at b ⊢;omega
 have t:f.q^2*S.R=delta S*(D.gj 2*Mi D 1+D.gj 1*Mi D 2):=by
  have h1:=uk2 S 1;have h2:=uk2 S 2;rw[derivative_mul] at h1 h2;rw[f.q2,derivative_mul];unfold delta Mi
  linear_combination D.gj 2*h1+D.gj 1*h2-CharTwo.two_eq_zero (R:=K[X])*D.gj 2*D.gj 1*S.R.derivative
 by_cases d:0<v4 i x (delta S)
 .obtain ⟨rn,rp⟩:=dR_mul i x S d
  have ar:=((a4 i x (D.gj 2)).mul r).weaken (show (4:ℤ)<=_ by omega)
  have o:=((a4 i x (D.gj 1)).mul s).weaken (show (4:ℤ)<=_ by omega)
  have p:=((a40 i x (C (D.y j))).mul der).weaken (show (4:ℤ)<=0+4 by decide)
  have m:At4 i x (D.gj 2*Mi D 1+D.gj 1*Mi D 2) 4:=by
   have l:=(ar.add o).add p
   rwa[derivative_mul,show _+_+_=D.gj 2*Mi D 1+D.gj 1*Mi D 2 from
    (show D.gj 2*(Mi D 1+C (D.y j)*(D.gj 1).derivative)+D.gj 1*(Mi D 2+C (D.y j)*(D.gj 2).derivative)+C (D.y j)*((D.gj 2).derivative*D.gj 1+D.gj 2*(D.gj 1).derivative)=_ by
     linear_combination CharTwo.two_eq_zero (R:=K[X])*C (D.y j)*(D.gj 2*(D.gj 1).derivative+D.gj 1*(D.gj 2).derivative))] at l
  have v:=(a4 i x (delta S)).mul m;rw[<-t] at v;have w:=v (mul_ne_zero (pow_ne_zero _ f.qn) rn);rw[vmul i x (pow_ne_zero _ f.qn) rn,vpow i x f.qn] at w;have:=f.vΔ i x;norm_num at w;omega
 have e:=congrArg (v4 i x) f.q2;rw[vpow i x f.qn] at e;have n:(D.gj 2*D.gj 1).derivative≠0:=by rw[<-f.q2];exact pow_ne_zero _ f.qn
 have v:=((a4 i x (D.gj 2)).mul (a4 i x (D.gj 1))).deriv n;have:=f.vΔ i x;norm_num only [Nat.cast_ofNat] at e;omega
include f in
lemma uAm6 (h:0< v4 i x (loc (ueZ D))):
  v4 i x f.Δ+1<=v4 i x f.q:=by
 obtain ⟨j,hj,hx⟩:=vloc i x h;have m:3<=D.k j:=(Finset.mem_filter.mp hj).2;obtain ⟨av,bv,_⟩:=f.u9E i x h;let π:=X-C (BinaryIRSProfile.domain j);have b:π≠0:=X_sub_C_ne_zero _
 have o:0<v4 i x π:=by
  apply (vroot i x b).mpr;rw[hx,veval];simp[π]
 have g:π^2∣Mi D 1+(D.gj 1*C (D.y j)).derivative:=
  (uAhb D j (by omega) (C (D.y j)) (by simp)).2.1
 have u:At4 i x (Mi D 1+(D.gj 1*C (D.y j)).derivative) 2:=by
  intro n;have:=vdvd i x n g;rw[vpow i x b] at this;norm_num only [Nat.cast_ofNat] at this;omega
 have l:At4 i x (Mi D 1) 2:=by
  have a:=((a4 i x (D.gj 1)).mul (a40 i x (C (D.y j)))).deriv;have p:=u.add (a.weaken (by omega))
  rw[add_assoc,CharTwo.add_self_eq_zero,add_zero] at p;exact p
 have eq:f.q^2*S.R=delta S*(D.gj 2*Mi D 1+D.gj 1*Mi D 2):=by
  have h1:=uk2 S 1;have h2:=uk2 S 2;rw[derivative_mul] at h1 h2;rw[f.q2,derivative_mul];unfold delta Mi
  linear_combination D.gj 2*h1+D.gj 1*h2-CharTwo.two_eq_zero (R:=K[X])*D.gj 2*D.gj 1*S.R.derivative
 by_cases d:0<v4 i x (delta S)
 .obtain ⟨rn,rp⟩:=dR_mul i x S d
  have ar:=((a4 i x (D.gj 2)).mul l).weaken (show (3:ℤ)<=_ by omega)
  have e:=((a4 i x (D.gj 1)).mul (a40 i x (Mi D 2))).weaken (show (3:ℤ)<=_ by omega)
  have v:=(a4 i x (delta S)).mul (ar.add e);rw[<-eq] at v;have w:=v (mul_ne_zero (pow_ne_zero _ f.qn) rn);rw[vmul i x (pow_ne_zero _ f.qn) rn,vpow i x f.qn] at w;have:=f.vΔ i x;norm_num at w;omega
 have c:=congrArg (v4 i x) f.q2;rw[vpow i x f.qn] at c;have n:(D.gj 2*D.gj 1).derivative≠0:=by rw[<-f.q2];exact pow_ne_zero _ f.qn
 have v:=((a4 i x (D.gj 2)).mul (a4 i x (D.gj 1))).deriv n;have:=f.vΔ i x;norm_num only [Nat.cast_ofNat] at c;omega
end
end Twin
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ}(f:ubr S q)
noncomputable section
namespace udK
variable {f} {s:f.udK}
lemma uBi8 (M:Matrix (Fin 4) (Fin 4) K[X])(k:Fin 4 -> K[X])(d B T:K[X])(g:∀i,d∣M i 0)(h:∀i,d∣M i 1)(b:∀i,T∣M i 0)(c:∀i,T∣M i 1)(a:∀i,B∣M i 2)(f:∀i,B∣M i 3)(e:∀i,T^2∣M i 3)(j:Fin 4):
 B*T^2*(if j.val<2 then d else 1)∣M.cramer k j:=by
 rw[Matrix.cramer_apply,Matrix.det_apply'];apply Finset.dvd_sum;intro σ _;apply dvd_mul_of_dvd_right;rw[Fin.prod_univ_four]
 fin_cases j<;>norm_num[Matrix.updateCol_ne,Matrix.updateCol_self]
 .rw[show B*T^2*d=d*B*T^2 by ring]
  exact mul_dvd_mul (mul_dvd_mul (dvd_mul_of_dvd_right (h _) _) (a _)) (e _)
 .rw[show B*T^2*d=d*B*T^2 by ring]
  exact mul_dvd_mul (mul_dvd_mul (dvd_mul_of_dvd_left (g _) _) (a _)) (e _)
 .rw[mul_comm B,sq]
  exact mul_dvd_mul (dvd_mul_of_dvd_left (mul_dvd_mul (b _) (c _)) _) (f _)
 .rw[mul_comm B,sq]
  exact dvd_mul_of_dvd_left (mul_dvd_mul (mul_dvd_mul (b _) (c _)) (a _)) _
lemma uBlV (s:f.udK)(pr:s.Prim) {d:K[X]}(t:d∣s.D)(w:∀ i,d∣s.u i)(M:Matrix (Fin 4) (Fin 4) K[X])(B T:K[X])(rows:∀i,∃z∈S,M i=f.row z/\d∣f.a z/\B∣f.b z/\T∣f.a z/\T^2∣f.b z):
 s.D*d*(B*T^2)∣M.det:=by
 choose z hz e using rows
 have p (i:Fin 4):d∣M i 0:=by rw[(e i).1];exact (e i).2.1
 have r (i:Fin 4):d∣M i 1:=by rw[(e i).1];exact dvd_mul_of_dvd_right (e i).2.1 (C ((z i)^q)^4)
 have g (i:Fin 4):T∣M i 0:=by rw[(e i).1];exact (e i).2.2.2.1
 have h (i:Fin 4):T∣M i 1:=by rw[(e i).1];exact dvd_mul_of_dvd_right (e i).2.2.2.1 (C ((z i)^q)^4)
 have l (i:Fin 4):B∣M i 2:=by rw[(e i).1];exact (e i).2.2.1
 have m (i:Fin 4):B∣M i 3:=by rw[(e i).1];exact dvd_mul_of_dvd_right (e i).2.2.1 (C ((z i)^q)^2)
 have t3 (i:Fin 4):T^2∣M i 3:=by rw[(e i).1];exact dvd_mul_of_dvd_right (e i).2.2.2.2 (C ((z i)^q)^2)
 have y:B*T^2∣M.det:=by rw[mul_comm];exact det_both M T B g h l m
 obtain ⟨E,me⟩:=y
 by_cases n:B*T^2=0
 .simp[me,n]
 choose k sol using fun i=>show s.D∣M i ⬝ᵥ s.localV by rw[(e i).1];exact s.local_dvd _ (hz i)
 have c (j:Fin 4):s.D*(if j.val<2 then d else 1)∣E*s.localV j:=by
  obtain ⟨x,xe⟩:=uBi8 M k d B T p r g h l m t3 j;have o:=u1r M k s.localV s.D sol j;rw[me,xe] at o;refine ⟨x,?_⟩;apply mul_left_cancel₀ n;linear_combination o
 have v:s.D*d∣E:=by
  apply s.uAal pr t w
  .intro j;fin_cases j
   .simpa [localV] using c 2
   .simpa [localV] using c 3
  .intro j;fin_cases j
   .exact c 0
   .exact c 1
 rw[me,mul_comm (s.D*d)];exact mul_dvd_mul_left _ v
namespace Square
open ucb
variable {r:f.Rich} {g:s.Square} {p:Parts (s:=s) r}
lemma AbRow.uDyw {z:K}(y:AbRow g p z):
 loc (Twin.ueZ y.D)∣f.a z/\loc (Twin.ueZ y.D)^2∣f.b z:=by
 let i:=algebraMap K (AlgebraicClosure K)
 have u (x:AlgebraicClosure K):
  v4 i x (loc (Twin.ueZ y.D))<=v4 i x (f.a z) /\
  v4 i x (loc (Twin.ueZ y.D)^2)<=v4 i x (f.b z):=by
  rw[vpow i x (udS _)]
  by_cases h:0<v4 i x (loc (Twin.ueZ y.D))
  .obtain ⟨a,b,_⟩:=y.w.u9E i x h
   rw[<-y.b,vmul i x f.hn y.b_ne] at b;rw[<-y.a] at a;have l:=congrArg (v4 i x) r.hl;rw[vmul i x f.hn (AbRow.low (r:=r))] at l;have:=vnn i x r.l;have:=Twin.ukH i x h;omega
  have:=vnn i x (f.a z);have:=vnn i x (f.b z);omega
 exact ⟨utX i (udS _) (fun x _=>(u x).1),
  utX i (pow_ne_zero _ (udS _)) (fun x _=>(u x).2)⟩
end Square
end udK
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitAbCover60
