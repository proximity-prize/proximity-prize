import ProximityPrize.SubmissionBinaryLower.GroupOfFourthAbFibre47
set_option Elab.async false
set_option linter.all false
section UnitAbCover60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
namespace DF
variable {S:pX D}(f:DF S)
section
variable {F:Type*} [Field F] [CharP F 2](i:K→+*F)(x:F)
noncomputable def ueZ (D:kA):=Finset.univ.filter fun j=>3<=D.k j
lemma urk:(loc (ueZ D)).natDegree=D.n3:=by
 unfold ueZ kA.n3
 exact ada (Finset.univ.filter fun j:I=>3<=D.k j)
omit [CharP F 2] in
lemma ukH(h:0< v4 i x (loc (ueZ D))):
  v4 i x jF=1/\v4 i x (loc (ueZ D))=1:=by
 have a:loc (ueZ D)∣jF:=by
  rw[bWV]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
 have:=agM i x aat a
 have:=ar3 i x
 omega
lemma l7I(y:K):
  op (D.gj 2) f.κ (jF*(D.gj 1*(S.R+delta S*C y)^2+
   (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2))=
    loc (ueL S)^4*f.E:=by
 rw[<-f.oe]
 unfold atw
 change _=op _ _ (jF*(D.gj 1*S.R^2+D.gj 0*(delta S)^2))
 rw[show jF*(D.gj 1*(S.R+delta S*C y)^2+
     (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2)=
    jF*(D.gj 1*S.R^2+D.gj 0*(delta S)^2)+(f.Δ*C y)^4*(D.gj 2*jF) by
      rw[add_pow_char _ _ 2,<-f.dd]
      linear_combination jF*D.gj 1*(C y)^2*f.Δ^4*CharTwo.two_eq_zero (R:=K[X]),
   op_add,ukk _ _ _ _ (ufG _) (uku _),
   a6w _ _ _ f.mh,mul_zero,add_zero]
include f in
lemma fyr(j:I)(b:x=i (BinaryIRSProfile.domain j))(q:3<=D.k j):
  GF i x (S.R+delta S*C (D.y j)) (v4 i x (loc (ueL S))) /\
  GF i x (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0) 5 /\
  3<=v4 i x (D.gj 1)/\1<=v4 i x (D.gj 2):=by
 let ℓ:=X-C (BinaryIRSProfile.domain j)
 have e:ℓ≠0:=X_sub_C_ne_zero _
 have o:0<v4 i x ℓ:=by
  apply(aol i x e).mpr
  rw[b,aDC];simp[ℓ]
 have a (n:ℕ)(g:K[X])(d:ℓ^n∣g):GF i x g (n:ℤ):=by
  intro l
  have:=agM i x l d
  rw[Qg i x e] at this
  exact(le_mul_of_one_le_right (Int.natCast_nonneg n) o).trans this
 have h:D.gj 1≠0:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
  rw[f.mm];exact mul_ne_zero aat f.m0)
 refine⟨?_,a 5 _ ((pow_dvd_pow _ (by omega:5<=2*D.k j-1)).trans (blJ D j)),
   a 3 _ ((pow_dvd_pow _ (by omega:3<=2*D.k j-3)).trans
    (ujA.ul2 (D:=D) j)) h,
   a 1 _ ((pow_dvd_pow _ (by omega:1<=2*D.k j-5)).trans (D.utB j)) D.GV⟩
 intro p
 by_cases m:0< v4 i x (loc (ueL S))
 case neg=>have:=FM i x (S.R+delta S*C (D.y j));omega
 obtain⟨k,hk,hx⟩:=ax7 i x m
 have r:k=j:=BinaryIRSProfile.domain.injective (i.injective (hx.symm.trans b))
 subst k
 have c:=uvu S (Finset.mem_filter.mp hk).1
 have y:0< v4 i x (S.R+delta S*C (D.y j)):=by
  apply(aol i x p).mpr
  rw[b,aDC,eval_add,eval_mul,eval_C,c]
  simp[delta,CharTwo.add_self_eq_zero]
 have:=ar3 i x
 have:=aCu i x S
 have:=FM i x (loc (low D))
 have:=FM i x (loc (off S))
 omega
lemma u9E(h:0< v4 i x (loc (ueZ D))):
  1<=v4 i x (D.gj 2)/\3<=v4 i x (D.gj 1) /\
  2*v4 i x (D.gj 2)-1+min (v4 i x (D.gj 1)+2*v4 i x (loc (ueL S)))
   (5+2*v4 i x (delta S))<=4*v4 i x (loc (ueL S))+v4 i x f.E:=by
 obtain⟨j,hj,hx⟩:=ax7 i x h
 obtain⟨r,c,b,a⟩:=f.fyr i x j hx (Finset.mem_filter.mp hj).2
 refine⟨a,b,?_⟩
 let J:=jF*(D.gj 1*(S.R+delta S*C (D.y j))^2+
   (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0)*(delta S)^2)
 have e:op (D.gj 2) f.κ J=loc (ueL S)^4*f.E:=f.l7I (D.y j)
 have g:op (D.gj 2) f.κ J≠0:=by
  rw[e];exact mul_ne_zero (pow_ne_zero _ (Ox _)) f.en
 have m:J≠0:=by intro z;simp[z,op] at g
 have k:=(a4 i x (D.gj 1)).mul (r.pow 2)
 have l:=c.mul ((a4 i x (delta S)).pow 2)
 have n:=((a4 i x jF).mul ((k.weaken (min_le_left _ _)).add (l.weaken (min_le_right _ _)))) m
 have d:=vop i x (D.gj 2) f.κ J g
 rw[e,Kh i x (pow_ne_zero _ (Ox _)) f.en,Qg i x (Ox _)] at d
 have:=ukH i x h
 unfold J at d
 norm_num at n d
 omega
lemma eiY(p:acG f)(h:0< v4 i x (loc (ueZ D))):
  3+v4 i x (loc (off S))<=v4 i x f.E /\
  (v4 i x f.E=3->v4 i x (delta S)<=4/\3<=v4 i x p.n):=by
 obtain⟨av,bv,ov⟩:=f.u9E i x h
 have r:=(ukH i x h).1
 have l:=FM i x (loc (low D))
 have o:=FM i x (loc (off S))
 have g:=FM i x (loc (ueL S))
 have m:=aCu i x S
 have d:=FM i x (delta S)
 have c:=a1B i x (pow_ne_zero 4 p.an)
  (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.GV) f.en)
  (mul_ne_zero aat (pow_ne_zero _ p.bn)) p.a4
 rw[Qg i x p.an,Kh i x (mul_ne_zero (C_ne_zero.mpr f.mn) D.GV) f.en,
   Kh i x (C_ne_zero.mpr f.mn) D.GV,aUp,Kh i x aat (pow_ne_zero _ p.bn),Qg i x p.bn] at c
 norm_num at c
 constructor
 ·omega
 intro k
 have bn:D.gj 1≠0:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
  rw[f.mm];exact mul_ne_zero aat f.m0)
 have a:=congrArg (v4 i x) p.meb
 rw[Kh i x (mul_ne_zero (mul_ne_zero aat f.en) bn) (pow_ne_zero _ (Ox _)),
   Kh i x (mul_ne_zero aat f.en) bn,Kh i x aat f.en,Qg i x (Ox _),
   Qg i x (mul_ne_zero aat p.nn),Kh i x aat p.nn] at a
 have b:=congrArg (v4 i x) p.qh
 rw[Q,Kh i x (mul_ne_zero f.qn (Ox _)) f.en,Kh i x f.qn (Ox _),
    Kh i x p.nn (pow_ne_zero _ p.an),Qg i x p.an] at b
 have j:=agM i x f.qn (show f.Δ∣f.q from ⟨_,f.qd⟩)
 have e:=f.vΔ i x
 norm_num at a b
 omega
end
section
open ubr
variable {F:Type*} [Field F] [CharP F 2](i:K →+* F)(x:F)
omit [CharP F 2] in
lemma bxM(h:0< v4 i x (loc (ueZ D))):v4 i x (loc (low D))=0:=by
 obtain⟨j,hj,hx⟩:=ax7 i x h
 have:=FM i x (loc (low D))
 by_contra! b
 obtain⟨w,hw,hwx⟩:=ax7 i x (show 0< v4 i x (loc (low D)) by omega)
 have a:w=j:=BinaryIRSProfile.domain.injective (i.injective (hwx.symm.trans hx))
 subst w
 exact(not_lt.mpr (le_trans (by decide:(2:ℕ)<=3) (Finset.mem_filter.mp hj).2))
  (Finset.mem_filter.mp hw).2
include f in
lemma iOo(h:0< v4 i x (loc (ueZ D))):
  v4 i x f.Δ+2<=v4 i x f.q:=by
 obtain⟨j,hj,hx⟩:=ax7 i x h
 have J:3<=D.k j:=(Finset.mem_filter.mp hj).2
 obtain⟨av,bv,_⟩:=f.u9E i x h
 let π:=X-C (BinaryIRSProfile.domain j)
 have o:π≠0:=X_sub_C_ne_zero _
 have H:0<v4 i x π:=by
  apply(aol i x o).mpr
  rw[hx,aDC];simp[π]
 have a (n:ℕ)(g:K[X])(d:π^n∣g):GF i x g (n:ℤ):=by
  intro E
  have v:=agM i x E d
  rw[Qg i x o] at v
  exact(le_mul_of_one_le_right (Int.natCast_nonneg n) H).trans v
 have z:GF i x (Mi D 1+C (D.y j)*(D.gj 1).derivative) 4:=by
  have b:π^4∣(D.ahV (D.y j) 1).comp (X^2):=(u03 _ _ 2).mpr
    ((pow_dvd_pow _ (show 2<=D.k j-(1:Fin 3).val by norm_num;omega)).trans (D.upQ j 1).1)
  apply a 4
  simpa [ahV,Bsh,Mi,ulj] using b
 have A:GF i x (Mi D 2+C (D.y j)*(D.gj 2).derivative) 2:=by
  have c:π^2∣(D.ahV (D.y j) 2).comp (X^2):=(u03 _ _ 1).mpr
    ((pow_dvd_pow _ (show 1<=D.k j-(2:Fin 3).val by norm_num;omega)).trans (D.upQ j 2).1)
  apply a 2
  simpa [ahV,Bsh,Mi,ulj] using c
 have e:GF i x (D.gj 2*D.gj 1).derivative 4:=by
  rw[<-f.q2]
  have G:(D.gj 2*D.gj 1).derivative≠0:=by rw[<-f.q2];exact pow_ne_zero _ f.qn
  have m:=((a4 i x (D.gj 2)).mul (a4 i x (D.gj 1))).deriv G
  rw[<-f.q2,Qg i x f.qn] at m
  intro _
  rw[Qg i x f.qn]
  norm_num at m ⊢
  omega
 have B:f.q^2*S.R=delta S*(D.gj 2*Mi D 1+D.gj 1*Mi D 2):=by
  have b:=uk2 S 1
  have c:=uk2 S 2
  rw[derivative_mul] at b c
  rw[f.q2,derivative_mul];unfold delta Mi
  linear_combination D.gj 2*b+D.gj 1*c-CharTwo.two_eq_zero (R:=K[X])*D.gj 2*D.gj 1*S.R.derivative
 by_cases d:0<v4 i x (delta S)
 ·obtain⟨rn,rp⟩:=bHI i x S d
  have s:=((a4 i x (D.gj 2)).mul z).weaken (show (4:ℤ)<=_ by omega)
  have t:=((a4 i x (D.gj 1)).mul A).weaken (show (4:ℤ)<=_ by omega)
  have u:=((PY i x (C (D.y j))).mul e).weaken (show (4:ℤ)<=0+4 by decide)
  have r:GF i x (D.gj 2*Mi D 1+D.gj 1*Mi D 2) 4:=by
   have l:=(s.add t).add u
   rwa[derivative_mul,show _+_+_=D.gj 2*Mi D 1+D.gj 1*Mi D 2 from
    (show D.gj 2*(Mi D 1+C (D.y j)*(D.gj 1).derivative)+D.gj 1*(Mi D 2+C (D.y j)*(D.gj 2).derivative)+C (D.y j)*((D.gj 2).derivative*D.gj 1+D.gj 2*(D.gj 1).derivative)=_ by
     linear_combination CharTwo.two_eq_zero (R:=K[X])*C (D.y j)*(D.gj 2*(D.gj 1).derivative+D.gj 1*(D.gj 2).derivative))] at l
  have v:=(a4 i x (delta S)).mul r
  rw[<-B] at v
  have w:=v (mul_ne_zero (pow_ne_zero _ f.qn) rn)
  rw[Kh i x (pow_ne_zero _ f.qn) rn,Qg i x f.qn] at w
  have:=f.vΔ i x
  norm_num at w
  omega
 have p:=congrArg (v4 i x) f.q2
 rw[Qg i x f.qn] at p
 have n:(D.gj 2*D.gj 1).derivative≠0:=by rw[<-f.q2];exact pow_ne_zero _ f.qn
 have v:=((a4 i x (D.gj 2)).mul (a4 i x (D.gj 1))).deriv n
 have:=f.vΔ i x
 norm_num only[Nat.cast_ofNat] at p
 omega
include f in
lemma hDn(h:0< v4 i x (loc (ueZ D))):
  v4 i x f.Δ+1<=v4 i x f.q:=by
 obtain⟨j,hj,hx⟩:=ax7 i x h
 have t:3<=D.k j:=(Finset.mem_filter.mp hj).2
 obtain⟨av,bv,_⟩:=f.u9E i x h
 let π:=X-C (BinaryIRSProfile.domain j)
 have e:π≠0:=X_sub_C_ne_zero _
 have z:0<v4 i x π:=by
  apply(aol i x e).mpr
  rw[hx,aDC];simp[π]
 have o:π^2∣Mi D 1+(D.gj 1*C (D.y j)).derivative:=
  (ftn D j (by omega) (C (D.y j)) (by simp)).2.1
 have u:GF i x (Mi D 1+(D.gj 1*C (D.y j)).derivative) 2:=by
  intro n
  have:=agM i x n o
  rw[Qg i x e] at this
  norm_num only[Nat.cast_ofNat] at this
  omega
 have s:GF i x (Mi D 1) 2:=by
  have a:=((a4 i x (D.gj 1)).mul (PY i x (C (D.y j)))).deriv
  have p:=u.add (a.weaken (by omega))
  rw[add_assoc,CharTwo.add_self_eq_zero,add_zero] at p
  exact p
 have r:f.q^2*S.R=delta S*(D.gj 2*Mi D 1+D.gj 1*Mi D 2):=by
  have b:=uk2 S 1
  have c:=uk2 S 2
  rw[derivative_mul] at b c
  rw[f.q2,derivative_mul];unfold delta Mi
  linear_combination D.gj 2*b+D.gj 1*c-CharTwo.two_eq_zero (R:=K[X])*D.gj 2*D.gj 1*S.R.derivative
 by_cases d:0<v4 i x (delta S)
 ·obtain⟨rn,rp⟩:=bHI i x S d
  have l:=((a4 i x (D.gj 2)).mul s).weaken (show (3:ℤ)<=_ by omega)
  have m:=((a4 i x (D.gj 1)).mul (PY i x (Mi D 2))).weaken (show (3:ℤ)<=_ by omega)
  have v:=(a4 i x (delta S)).mul (l.add m)
  rw[<-r] at v
  have w:=v (mul_ne_zero (pow_ne_zero _ f.qn) rn)
  rw[Kh i x (pow_ne_zero _ f.qn) rn,Qg i x f.qn] at w
  have:=f.vΔ i x
  norm_num at w
  omega
 have g:=congrArg (v4 i x) f.q2
 rw[Qg i x f.qn] at g
 have n:(D.gj 2*D.gj 1).derivative≠0:=by rw[<-f.q2];exact pow_ne_zero _ f.qn
 have v:=((a4 i x (D.gj 2)).mul (a4 i x (D.gj 1))).deriv n
 have:=f.vΔ i x
 norm_num only[Nat.cast_ofNat] at g
 omega
end
end DF
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}(f:ubr S q)
noncomputable section
namespace TD
variable {f}{s:f.TD}
lemma lss(M:Matrix (Fin 4) (Fin 4) K[X])(k:Fin 4->K[X])
 (d B T:K[X])
 (d0:∀i,d∣M i 0)(d1:∀i,d∣M i 1)
 (b:∀i,T∣M i 0)(c:∀i,T∣M i 1)
 (a:∀i,B∣M i 2)(f:∀i,B∣M i 3)
 (e:∀i,T^2∣M i 3)(j:Fin 4):
 B*T^2*(if j.val<2 then d else 1)∣M.cramer k j:=by
 rw[Matrix.cramer_apply,Matrix.det_apply']
 apply Finset.dvd_sum
 intro σ _
 apply dvd_mul_of_dvd_right
 rw[Fin.prod_univ_four]
 fin_cases j<;>norm_num[Matrix.updateCol_ne,Matrix.updateCol_self]
 ·rw[show B*T^2*d=d*B*T^2 by ring]
  exact mul_dvd_mul (mul_dvd_mul (dvd_mul_of_dvd_right (d1 _) _) (a _)) (e _)
 ·rw[show B*T^2*d=d*B*T^2 by ring]
  exact mul_dvd_mul (mul_dvd_mul (dvd_mul_of_dvd_left (d0 _) _) (a _)) (e _)
 ·rw[mul_comm B,sq]
  exact mul_dvd_mul (dvd_mul_of_dvd_left (mul_dvd_mul (b _) (c _)) _) (f _)
 ·rw[mul_comm B,sq]
  exact dvd_mul_of_dvd_left (mul_dvd_mul (mul_dvd_mul (b _) (c _)) (a _)) _
lemma lvu(s:f.TD)(y:s.asD){d:K[X]}(t:d∣s.D)(du:∀ i,d∣s.u i)
 (M:Matrix (Fin 4) (Fin 4) K[X])(B T:K[X])
 (rows:∀i,∃z∈S,M i=f.row z/\d∣f.a z/\B∣f.b z/\T∣f.a z/\T^2∣f.b z):
 s.D*d*(B*T^2)∣M.det:=by
 choose z hz e using rows
 have p (i:Fin 4):d∣M i 0:=by rw[(e i).1];exact(e i).2.1
 have r (i:Fin 4):d∣M i 1:=by rw[(e i).1];exact dvd_mul_of_dvd_right (e i).2.1 (C ((z i)^q)^4)
 have g (i:Fin 4):T∣M i 0:=by rw[(e i).1];exact(e i).2.2.2.1
 have h (i:Fin 4):T∣M i 1:=by rw[(e i).1];exact dvd_mul_of_dvd_right (e i).2.2.2.1 (C ((z i)^q)^4)
 have l (i:Fin 4):B∣M i 2:=by rw[(e i).1];exact(e i).2.2.1
 have m (i:Fin 4):B∣M i 3:=by rw[(e i).1];exact dvd_mul_of_dvd_right (e i).2.2.1 (C ((z i)^q)^2)
 have A (i:Fin 4):T^2∣M i 3:=by rw[(e i).1];exact dvd_mul_of_dvd_right (e i).2.2.2.2 (C ((z i)^q)^2)
 have w:B*T^2∣M.det:=by rw[mul_comm];exact iMr M T B g h l m
 obtain⟨E,me⟩:=w
 by_cases n:B*T^2=0
 ·simp[me,n]
 choose k sol using fun i=>show s.D∣M i ⬝ᵥ s.a9x by rw[(e i).1];exact s.fQI _ (hz i)
 have c (j:Fin 4):s.D*(if j.val<2 then d else 1)∣E*s.a9x j:=by
  obtain⟨x,xe⟩:=lss M k d B T p r g h l m A j
  have o:=u1r M k s.a9x s.D sol j
  rw[me,xe] at o
  refine⟨x,?_⟩
  apply mul_left_cancel₀ n
  linear_combination o
 have v:s.D*d∣E:=by
  apply s.fnO y t du
  ·intro j;fin_cases j
   ·simpa [a9x] using c 2
   ·simpa [a9x] using c 3
  ·intro j;fin_cases j
   ·exact c 0
   ·exact c 1
 rw[me,mul_comm (s.D*d)]
 exact mul_dvd_mul_left _ v
namespace adR
open ucb
variable {r:f.abH}{g:s.adR}{p:age (s:=s) r}
lemma ah5.m03{z:K}(y:ah5 g p z):
 loc (DF.ueZ y.D)∣f.a z/\loc (DF.ueZ y.D)^2∣f.b z:=by
 let i:=algebraMap K (AlgebraicClosure K)
 have u (x:AlgebraicClosure K):
  v4 i x (loc (DF.ueZ y.D))<=v4 i x (f.a z) /\
  v4 i x (loc (DF.ueZ y.D)^2)<=v4 i x (f.b z):=by
  rw[Qg i x (Ox _)]
  by_cases h:0<v4 i x (loc (DF.ueZ y.D))
  ·obtain⟨a,b,_⟩:=y.w.u9E i x h
   rw[<-y.b,Kh i x f.hn y.aDh] at b
   rw[<-y.a] at a
   have l:=congrArg (v4 i x) r.hl
   rw[Kh i x f.hn (ah5.low (r:=r))] at l
   have:=FM i x r.l
   have:=DF.ukH i x h
   omega
  have:=FM i x (f.a z)
  have:=FM i x (f.b z)
  omega
 exact⟨utX i (Ox _) (fun x _=>(u x).1),
  utX i (pow_ne_zero _ (Ox _)) (fun x _=>(u x).2)⟩
