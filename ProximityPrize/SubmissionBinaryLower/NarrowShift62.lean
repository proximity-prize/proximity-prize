import ProximityPrize.SubmissionBinaryLower.NarrowPrefix67
import ProximityPrize.SubmissionBinaryLower.Joint32Lift71
import ProximityPrize.SubmissionBinaryLower.HighLayer71
import ProximityPrize.SubmissionBinaryLower.CubeLayer71
import ProximityPrize.SubmissionBinaryLower.MassCancelG69
import ProximityPrize.SubmissionBinaryLower.AffineRank71
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by decide)
local notation "oT" => (by omega)
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5400
namespace ProximityPrize.SubmissionBinaryLower.DE.uvA
open Polynomial Fq uoI ujy
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
local notation (priority:=high) "X" => Polynomial.X
private lemma wb[PerfectRing F 2](i:ℕ)(p:F[X]):
    ∃ q:F[X],residue 256 i p=Polynomial.X^i*q^256:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>
    obtain⟨a,ea⟩ := hp
    obtain⟨b,eb⟩ := hq
    exact⟨a+b,by rw[residue_add,ea,eb,show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
  | monomial n c=>
    by_cases e:n % 256=i
    · have h:residue 256 i (monomial n c)=monomial n c:=by
        ext j
        by_cases k:n=j
        ·subst j;simp[coeff_residue,e]
        ·simp[coeff_residue,coeff_monomial,k]
      let z:=((frobeniusEquiv F 2).symm^[8]) c
      have d:z^256=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 8
      refine⟨C z*Polynomial.X^(n/256), ?_⟩
      rw[h, <- C_mul_X_pow_eq_monomial,mul_pow, <- map_pow,d, <- pow_mul,mul_left_comm, <- pow_add,
        show i+n/256*256=n by omega]
    · refine⟨0, ?_⟩
      rw[zero_pow (by decide:(256:ℕ)≠0),mul_zero]
      ext j
      by_cases k:n=j
      ·subst j;simp[coeff_residue,e]
      ·simp[coeff_residue,coeff_monomial,k]
private def wf(i:ℕ)(p:F[X][X]):F[X][X]:=
 AddMonoidAlgebra.ofCoeff (p.coeff.filter (fun n=>n % 256=i))
private lemma wx(i:ℕ)(p:F[X][X])(n:ℕ):
 (wf i p).coeff n=if n % 256=i then p.coeff n else 0:=by
 rw[wf,AddMonoidAlgebra.coeff_ofCoeff,Finsupp.filter_apply]
private lemma wy(i:ℕ)(p q:F[X][X]):
 wf i (p+q)=wf i p+wf i q:=by
 ext n
 simp only[wx,coeff_add]
 split_ifs<;>simp
private lemma wS(i:ℕ)(a:F[X])(p:F[X][X]):
 wf i (C a*p)=C a*wf i p:=by
 ext n
 simp only[wx,coeff_C_mul]
 split_ifs<;>simp
private lemma uj(i:ℕ)(p:F[X][X]):
 wf i (X^256*p)=X^256*wf i p:=by
 ext n
 simp only[wx,coeff_X_pow_mul']
 split_ifs<;>simp<;>omega
private lemma wE(i:ℕ){p:F[X][X]}(a:(X+C X)^256∣p):
 (wf i p).eval X=0:=by
 obtain⟨v,rfl⟩ := a
 rw[show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2,show (2:ℕ)^8=256 by decide,
  add_mul, <- map_pow,wy,uj,wS]
 simp[CharTwo.add_self_eq_zero]
private lemma wD(i:ℕ)(p a:F[X]):
 (wf i (C a*OX p)).eval X=a*residue 256 i p:=by
 have b:wf i (OX p)=OX (residue 256 i p):=by
  ext n
  simp only[wx,OX,coeff_map,coeff_residue]
  split_ifs<;>simp
 rw[wS,b,eval_mul,eval_C,OX,eval_map,eval₂_C_X]
private lemma wA(p:F[X]):Bivariate.swap (OX p)=C p:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>simp only[OX,Polynomial.map_add,map_add] at *;rw[hp,hq]
 | monomial j x=>
  rw[<- C_mul_X_pow_eq_monomial]
  simp only[OX,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
   map_mul,map_pow,Bivariate.swap_C_C,Bivariate.swap_Y]
private lemma wB(p:F[X]):Bivariate.swap (step p)=step p:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>simp only[step,OX,Polynomial.map_add,add_comp,map_add] at *;rw[hp,hq]
 | monomial j x=>
  rw[<- C_mul_X_pow_eq_monomial]
  simp only[step,OX,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
   mul_comp,C_comp,pow_comp,X_comp,map_mul,map_pow,map_add,Bivariate.swap_C_C,Bivariate.swap_Y,
   Bivariate.swap_C,add_comm]
private lemma wL(p:F[X][X])(i j:ℕ):
 ((Bivariate.swap p).coeff i).coeff j=(p.coeff j).coeff i:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>simp only[map_add,coeff_add,hp,hq]
 | monomial n p=>
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>simp only[map_add,coeff_add,hp,hq]
  | monomial m c=>
   rw[Bivariate.swap_monomial_monomial]
   by_cases a:m=i<;>by_cases b:n=j<;>simp[coeff_monomial,Finsupp.single_apply, *]
private lemma wo{R:Finset F}(P:F[X][X])
 (a:(Bivariate.swap P).natDegree < R.card)
 (zero: ∀ x∈R,X^256∣P.map (evalRingHom x)):
 (X+C X)^256∣taylorAlgHom X P:=by
 have u:X^256∣P:=by
  apply X_pow_dvd_iff.mpr
  intro j c
  apply bms _ R
  · apply lt_of_le_of_lt _ a
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i b
    rw[<- wL,coeff_eq_zero_of_natDegree_lt b,coeff_zero]
  · intro x d
    have h:=X_pow_dvd_iff.mp (zero x d) j c
    simpa using h
 simpa using _root_.map_dvd (taylorAlgHom X) u
variable {S:Source F}{p h l:F[X]}
private def wc(w:Fin 3->Fin 3->F[X])(e p h l:F[X]):F[X][X]:=
 ∑ i, ∑ j,step (w i j)*(C e*OX h+C p)^i.val*C e^(2-i.val)*OX l^j.val
private lemma wv{w:Fin 3->Fin 3->F[X]}{e:F[X]}{k d:ℕ}
 (c: ∀ i j,(w i j).natDegree<=k)(a:e.natDegree<=d)(b:p.natDegree<=d):
 (Bivariate.swap (wc w e p h l)).natDegree<=k+2*d:=by
 simp only[wc,map_sum,map_mul,map_add,map_pow,wB,wA,Bivariate.swap_C]
 apply natDegree_sum_le_of_forall_le
 intro i _
 apply natDegree_sum_le_of_forall_le
 intro j _
 have m:(OX e*C h+OX p).natDegree<=d:=
  (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans
   (by rw[natDegree_C,add_zero];exact(aev e).trans a)) ((aev p).trans b))
 apply natDegree_mul_le.trans
 rw[natDegree_pow,natDegree_C,mul_zero,add_zero]
 apply natDegree_mul_le.trans
 rw[natDegree_pow]
 apply(Nat.add_le_add natDegree_mul_le (Nat.mul_le_mul_left _ ((aev e).trans a))).trans
 rw[natDegree_pow]
 apply(Nat.add_le_add_right (Nat.add_le_add ((bGx _).trans (c i j)) (Nat.mul_le_mul_left _ m)) _).trans
 rw[add_assoc,<-add_mul,show i.val+(2-i.val)=2 by omega]
private lemma wC{A:Type} [CommRing A](σ:F →+* A)(x y:A)
 (w:Fin 3->Fin 3->F[X])(e p h l:F[X]):
 see σ y x (wc w e p h l)=
 ∑ i,∑ j,(w i j).eval₂ σ (x+y)*(e.eval₂ σ x*h.eval₂ σ y+p.eval₂ σ x)^i.val *
  (e.eval₂ σ x)^(2-i.val)*(l.eval₂ σ y)^j.val:=by
 simp only[wc,map_sum,map_mul,map_add,map_pow,ajZ,bO4,ats,add_comm]
private lemma wM{w:Fin 3->Fin 3->F[X]}(f:Frame S 256 8192 h l p)
 (g:(∑ i,∑ j,w i j*h^i.val*S.U^j.val*(S.e^256)^(2-j.val))=0)
 (x:F)(d:S.J.eval x=0/\S.U.eval x=0/\S.e.eval x≠0):
 X^256∣(wc w S.e p h l).map (evalRingHom x):=by
 let I:=Ideal.span ({(X:F[X])^256}:Set F[X])
 let A:=F[X] ⧸ I
 let q:F[X] →+* A:=Ideal.Quotient.mk I
 rw[<- Ideal.mem_span_singleton,<-Ideal.Quotient.eq_zero_iff_mem]
 change q _=0
 rcases subsingleton_or_nontrivial A with G|o
 ·exact Subsingleton.elim _ _
 letI:Nontrivial A:=o
 let σ:F →+* A:=q.comp C
 let y:=q X
 let a:=σ x
 haveI:CharP A 2:=charP_of_injective_ringHom σ.injective 2
 have nil:y^(2^8)=0:=by
  unfold y
  rw[<-map_pow]
  exact(Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have b (t:F[X]):t.eval₂ σ a=σ (t.eval x):=eval₂_at_apply _ _
 have r:IsUnit (S.e.eval₂ σ a):=by rw[b];exact(isUnit_iff_ne_zero.mpr d.2.2).map σ
 have n:S.e.eval₂ σ a*h.eval₂ σ a=p.eval₂ σ a:=by
  have z:S.J.eval₂ σ a=0:=by rw[b,d.1,map_zero]
  rw[f.ej,eval₂_add,eval₂_mul,mul_comm] at z
  simpa only[CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
 have m:S.e.eval₂ σ a*h.eval₂ σ y+p.eval₂ σ a=S.e.eval₂ σ a*h.eval₂ σ (a+y):=by
  rw[f.high A σ a y,<-n,mul_add,add_comm]
 have u:S.U.eval₂ σ (a+y)=l.eval₂ σ y*(S.e.eval₂ σ a)^256:=by
  have z:S.U.eval₂ σ a=0:=by rw[b,d.2.1,map_zero]
  rw[f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow] at z
  rw[f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,f.low A σ a y,
    show (256:ℕ)=2^8 by decide,axz σ a y 8 nil,axz σ a y 8 nil]
  linear_combination z
 have c:(q.comp (mapRingHom (evalRingHom x)))=
  (see σ y a):=by
  ext<;>simp[see,σ,a,y]
 change (q.comp (mapRingHom (evalRingHom x))) (wc w S.e p h l)=0
 rw[c]
 rw[wC,m]
 apply(r.pow 512).mul_right_inj.mp
 rw[mul_zero]
 have k:=congrArg (eval₂RingHom σ (a+y)) g
 simp only[map_zero,map_sum,map_mul,map_pow,coe_eval₂RingHom,u,
   show (256:ℕ)=2^8 by decide,axz σ a y 8 nil] at k
 rw[<- mul_zero ((S.e.eval₂ σ a)^2),<-k]
 simp only[Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 rw[mul_pow,mul_pow]
 have D:=show i.val+(2-i.val)=2 by omega
 have E:=show j.val+(2-j.val)=2 by omega
 generalize (S.e.eval₂ σ a)=v
 have s:v^i.val*v^(2-i.val)=v^2:=by rw[<-pow_add,D]
 have B:(v^(2^8))^j.val*(v^(2^8))^(2-j.val)=v^512:=by rw[<-pow_add,E,<-pow_mul];rfl
 linear_combination (w i j).eval₂ σ (a+y)*(h.eval₂ σ (a+y))^i.val*(l.eval₂ σ y)^j.val *
   (v^512*s-v^2*B)
private lemma wH(p:F[X]):
 taylorAlgHom X (step p)=OX p:=by
 change taylor X (taylor X (OX p))=_
 rw[taylor_taylor,CharTwo.add_self_eq_zero,taylor_zero]
private lemma wl(p:F[X])(e:agF p):
 taylorAlgHom X (OX p)=C p+OX p:=by
 have a:=e (F[X][X]) (C.comp C) (C X) X
 have b:eval₂RingHom ((C:F[X] →+* F[X][X]).comp C) (C X)=
   C.comp (RingHom.id F[X]):=by ext<;>simp
 have c:eval₂RingHom ((C:F[X] →+* F[X][X]).comp C) X=mapRingHom C:=by ext<;>simp
 have d:eval₂RingHom ((C:F[X] →+* F[X][X]).comp C) (C X+X)=
   (taylorAlgHom X).toRingHom.comp (mapRingHom C):=by
  have f (v:F[X][X]):(taylorAlgHom X) v=taylor X v:=rfl
  ext<;>simp[f,taylor_apply,add_comm]
 exact(DFunLike.congr_fun d p).symm.trans (a.trans
  (congrArg₂ (· + ·) (DFunLike.congr_fun b p) (DFunLike.congr_fun c p)))
def bhj(e r L:F[X]):Prop:=
 ∀ a b c d f g h i j:F[X],
  a^256*e^2+b^256*r*e+c^256*r^2+d^256*L*e^2+f^256*L*r*e +
   g^256*L*r^2+h^256*L^2*e^2+i^256*L^2*r*e+j^256*L^2*r^2=0 ->
  a=0/\b=0/\c=0/\d=0/\f=0/\g=0/\h=0/\i=0/\j=0
private def wi(e r L a b c d f g h i j:F[X]):F[X][X]:=
 C (e^2)*OX a+C (r*e)*OX b+C (r^2)*OX c +
 C (L*e^2)*OX d+C (L*r*e)*OX f+C (L*r^2)*OX g +
 C (L^2*e^2)*OX h+C (L^2*r*e)*OX i+C (L^2*r^2)*OX j
private lemma wR[PerfectRing F 2]{e r L:F[X]}(m:bhj e r L)
 (a b c d f g h i j:F[X])
 (o:(X+C X)^256∣wi e r L a b c d f g h i j):
 a=0/\b=0/\c=0/\d=0/\f=0/\g=0/\h=0/\i=0/\j=0:=by
 have k (t:ℕ):
   residue 256 t a=0/\residue 256 t b=0/\residue 256 t c=0 /\
   residue 256 t d=0/\residue 256 t f=0/\residue 256 t g=0 /\
   residue 256 t h=0/\residue 256 t i=0/\residue 256 t j=0:=by
  have z:=wE t o
  simp only[wi,wy,eval_add,wD] at z
  obtain⟨a',ha⟩ := wb t a
  obtain⟨b',hb⟩ := wb t b
  obtain⟨c',hc⟩ := wb t c
  obtain⟨d',hd⟩ := wb t d
  obtain⟨f',hf⟩ := wb t f
  obtain⟨g',hg⟩ := wb t g
  obtain⟨h',hh⟩ := wb t h
  obtain⟨i',hi⟩ := wb t i
  obtain⟨j',hj⟩ := wb t j
  rw[ha,hb,hc,hd,hf,hg,hh,hi,hj] at z ⊢
  obtain⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := m a' b' c' d' f' g' h' i' j' (by
   apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R:=F)))
   linear_combination z)
  simp
 have l (v:F[X])(z: ∀ t,residue 256 t v=0):v=0:=by
  ext n
  simpa using congrArg (fun p:F[X]=>p.coeff n) (z (n%256))
 exact⟨l a (fun t=>(k t).1),l b (fun t=>(k t).2.1),l c (fun t=>(k t).2.2.1),
   l d (fun t=>(k t).2.2.2.1),l f (fun t=>(k t).2.2.2.2.1),
   l g (fun t=>(k t).2.2.2.2.2.1),l h (fun t=>(k t).2.2.2.2.2.2.1),
   l i (fun t=>(k t).2.2.2.2.2.2.2.1),l j (fun t=>(k t).2.2.2.2.2.2.2.2)⟩
private lemma ww{e:F[X]}(w:Fin 3->Fin 3->F[X])(b:agF h)(c:agF l):
 taylorAlgHom X (wc w e p h l)=
 wi e (e*h+p) l
  (w 0 0+w 1 0*h+w 2 0*h^2+w 0 1*l+w 1 1*h*l+w 2 1*h^2*l+w 0 2*l^2+w 1 2*h*l^2+w 2 2*h^2*l^2)
  (w 1 0+w 1 1*l+w 1 2*l^2) (w 2 0+w 2 1*l+w 2 2*l^2)
  (w 0 1+w 1 1*h+w 2 1*h^2) (w 1 1) (w 2 1)
  (w 0 2+w 1 2*h+w 2 2*h^2) (w 1 2) (w 2 2):=by
 have a (v:F[X]):taylorAlgHom X (C v)=C v:=taylor_C _ _
 simp only[wc,map_sum,map_mul,map_add,map_pow,a,wH,wl _ b,wl _ c,
   Fin.sum_univ_three,Fin.val_zero,Fin.val_one,Fin.val_two,Nat.sub_zero,
   show (2:ℕ)-1=1 by decide,Nat.sub_self,pow_zero,pow_one,mul_one]
 simp only[wi,OX,map_add,map_mul,map_pow,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
   add_pow_char _ _ 2]
 ring_nf
 simp only[CharTwo.two_eq_zero,mul_zero,add_zero,zero_add]
private lemma wz[PerfectRing F 2]{R:Finset F}(f:Frame S 256 8192 h l p)
 (z:agz S R)(EV:1044 < R.card)(o:S.e.natDegree<=58)(q:p.natDegree<=58)
 (k:bhj S.e (S.e*h+p) l)
 (w:Fin 3->Fin 3->F[X])(r: ∀ i j,(w i j).natDegree<=928)
 (m:(∑ i,∑ j,w i j*h^i.val*S.U^j.val*(S.e^256)^(2-j.val))=0):
 ∀ i j,w i j=0:=by
 have n:=wo (wc w S.e p h l) ((wv r o q).trans_lt EV)
  (fun x y=>wM f m x (z _ y))
 rw[ww w f.high f.low] at n
 obtain⟨a,b,c,d,u,v,g,i,j⟩ := wR k _ _ _ _ _ _ _ _ _ n
 simp only[u,v,i,j,zero_mul,add_zero] at b c d g
 simp only[u,v,i,j,b,c,d,g,zero_mul,add_zero] at a
 intro s t
 fin_cases s<;>fin_cases t<;>first | exact a | exact b | exact c | exact d | exact u | exact v | exact g | exact i | exact j
lemma hOW[PerfectRing F 2]{R:Finset F}(f:Frame S 256 8192 h l p)
 (u:agz S R)(s:h.natDegree=8192)(K:8192<=S.U.natDegree)(J:S.U.natDegree<=14975)
 (k:bhj S.e (S.e*h+p) l):
 8*R.card<=17312+2*S.U.natDegree:=by
 by_cases m:R.card<=1044
 ·omega
 have top:=f.top
 have y:S.e.natDegree<=58:=by omega
 have A:p.natDegree<=58:=by omega
 have o:=f.u4e s oQ 58 oT
 obtain⟨_,_,pu,pv⟩ := f.pack le_rfl
 let B (z:Fin 3×Fin 3×Fin 929):F[X]:=
   h^z.1.val*S.U^z.2.1.val*(S.e^256)^(2-z.2.1.val)*X^z.2.2.val
 have G (z):GQ S 2 (2*S.ℓ) (2*58+928) (B z):=by
  have D:GQ S 2 0 (2*58) (h^z.1.val):=by
   have q:=(o.1.pow (2-z.1.val)).mul (o.2.pow z.1.val)
   have g:z.1.val<=2:=by omega
   rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    <- add_mul,Nat.sub_add_cancel g] at q
   exact q
  have E:GQ S 0 (2*S.ℓ) 0 (S.U^z.2.1.val*(S.e^256)^(2-z.2.1.val)):=by
   have q:=(pu.pow z.2.1.val).mul (pv.pow (2-z.2.1.val))
   rw[mul_zero,mul_zero,zero_add,<-add_mul,show z.2.1.val+(2-z.2.1.val)=2 by omega,
     f.len] at q
   rw[f.len]
   exact q
  simpa only[B,add_zero,zero_add,<-mul_assoc] using ((D.mul E).shift z.2.2.val).raise
    (c':=2*58+928) oT
 have d (z):(B z).natDegree<=16384+2*S.U.natDegree+928:=by
  have v:(h^z.1.val).natDegree<=16384:=by rw[natDegree_pow,s];omega
  have x:(S.U^z.2.1.val*(S.e^256)^(2-z.2.1.val)).natDegree<=2*S.U.natDegree:=by
   apply natDegree_mul_le.trans
   rw[natDegree_pow,natDegree_pow,natDegree_pow]
   apply(Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree<=S.U.natDegree by omega)) _).trans
   rw[<-add_mul,show z.2.1.val+(2-z.2.1.val)=2 by omega]
  unfold B
  rw[mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add v x)) (by rw[natDegree_X_pow];omega))
 have b (w:Fin 3×Fin 3×Fin 929->F)(nz:w≠0):
  (∑ z,C (w z)*B z)≠0:=by
  intro g
  let r (i j:Fin 3):F[X]:=row (fun t:Fin 929=>w (i,j,t))
  have n:(∑ i,∑ j,r i j*h^i.val*S.U^j.val*(S.e^256)^(2-j.val))=0:=by
   rw[<-g,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro i _
   rw[Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold r row
   rw[Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro t _
   unfold B
   ring
  have H:=wz f u oT y A k r (fun _ _=>arF _) n
  apply nz
  funext ⟨i,j,t⟩
  exact row_zero (fun t:Fin 929=>w (i,j,t)) (H i j) t
 have c:(2*58+928+1)*8 < Fintype.card (Fin 3×Fin 3×Fin 929):=by
   simp only[Fintype.card_prod,Fintype.card_fin]
   decide
 obtain⟨Q,qn,qd,jS⟩ := atq S B 2 (2*S.ℓ) (2*58+928) 8 _ G d b
    (by rw[f.len];decide) c
 have a:Pb S ((16384+2*S.U.natDegree+928)/8):=⟨8,by decide,Q,qn,by omega,jS⟩
 have I:=aju a u
 omega
lemma MS[PerfectRing F 2]{R:Finset F}(f:Frame S 256 8192 h l p)
 (g:agz S R)(c:h.natDegree=8192)(d:8192<=S.U.natDegree)(j:S.U.natDegree<=14080)
 (a:bhj S.e (S.e*h+p) l):
 3*R.card<=4550+S.U.natDegree:=by
 have b:=hOW f g c d oT a
 omega
private def wd(w:Fin 4->Fin 2->F[X])(e p h l:F[X]):F[X][X]:=
 ∑ i, ∑ j,step (w i j)*(C e*OX h+C p)^i.val*C e^(3-i.val)*OX l^j.val
private lemma wG{w:Fin 4->Fin 2->F[X]}{e:F[X]}{k d:ℕ}
 (c: ∀ i j,(w i j).natDegree<=k)(a:e.natDegree<=d)(b:p.natDegree<=d):
 (Bivariate.swap (wd w e p h l)).natDegree<=k+3*d:=by
 simp only[wd,map_sum,map_mul,map_add,map_pow,wB,wA,Bivariate.swap_C]
 apply natDegree_sum_le_of_forall_le
 intro i _
 apply natDegree_sum_le_of_forall_le
 intro j _
 have m:(OX e*C h+OX p).natDegree<=d:=
  (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans
   (by rw[natDegree_C,add_zero];exact(aev e).trans a)) ((aev p).trans b))
 apply natDegree_mul_le.trans
 rw[natDegree_pow,natDegree_C,mul_zero,add_zero]
 apply natDegree_mul_le.trans
 rw[natDegree_pow]
 apply(Nat.add_le_add natDegree_mul_le (Nat.mul_le_mul_left _ ((aev e).trans a))).trans
 rw[natDegree_pow]
 apply(Nat.add_le_add_right (Nat.add_le_add ((bGx _).trans (c i j)) (Nat.mul_le_mul_left _ m)) _).trans
 rw[add_assoc,<-add_mul,show i.val+(3-i.val)=3 by omega]
private lemma wU{A:Type} [CommRing A](σ:F →+* A)(x y:A)
 (w:Fin 4->Fin 2->F[X])(e p h l:F[X]):
 see σ y x (wd w e p h l)=
 ∑ i,∑ j,(w i j).eval₂ σ (x+y)*(e.eval₂ σ x*h.eval₂ σ y+p.eval₂ σ x)^i.val *
  (e.eval₂ σ x)^(3-i.val)*(l.eval₂ σ y)^j.val:=by
 simp only[wd,map_sum,map_mul,map_add,map_pow,ajZ,bO4,ats,add_comm]
private lemma wV{w:Fin 4->Fin 2->F[X]}(f:Frame S 256 8192 h l p)
 (g:(∑ i,∑ j,w i j*h^i.val*S.U^j.val*(S.e^256)^(1-j.val))=0)
 (x:F)(d:S.J.eval x=0/\S.U.eval x=0/\S.e.eval x≠0):
 X^256∣(wd w S.e p h l).map (evalRingHom x):=by
 let I:=Ideal.span ({(X:F[X])^256}:Set F[X])
 let A:=F[X] ⧸ I
 let q:F[X] →+* A:=Ideal.Quotient.mk I
 rw[<- Ideal.mem_span_singleton,<-Ideal.Quotient.eq_zero_iff_mem]
 change q _=0
 rcases subsingleton_or_nontrivial A with G|o
 ·exact Subsingleton.elim _ _
 letI:Nontrivial A:=o
 let σ:F →+* A:=q.comp C
 let y:=q X
 let a:=σ x
 haveI:CharP A 2:=charP_of_injective_ringHom σ.injective 2
 have nil:y^(2^8)=0:=by
  unfold y
  rw[<-map_pow]
  exact(Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have b (t:F[X]):t.eval₂ σ a=σ (t.eval x):=eval₂_at_apply _ _
 have r:IsUnit (S.e.eval₂ σ a):=by rw[b];exact(isUnit_iff_ne_zero.mpr d.2.2).map σ
 have n:S.e.eval₂ σ a*h.eval₂ σ a=p.eval₂ σ a:=by
  have z:S.J.eval₂ σ a=0:=by rw[b,d.1,map_zero]
  rw[f.ej,eval₂_add,eval₂_mul,mul_comm] at z
  simpa only[CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
 have m:S.e.eval₂ σ a*h.eval₂ σ y+p.eval₂ σ a=S.e.eval₂ σ a*h.eval₂ σ (a+y):=by
  rw[f.high A σ a y,<-n,mul_add,add_comm]
 have u:S.U.eval₂ σ (a+y)=l.eval₂ σ y*(S.e.eval₂ σ a)^256:=by
  have z:S.U.eval₂ σ a=0:=by rw[b,d.2.1,map_zero]
  rw[f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow] at z
  rw[f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,f.low A σ a y,
    show (256:ℕ)=2^8 by decide,axz σ a y 8 nil,axz σ a y 8 nil]
  linear_combination z
 have c:(q.comp (mapRingHom (evalRingHom x)))=
  (see σ y a):=by
  ext<;>simp[see,σ,a,y]
 change (q.comp (mapRingHom (evalRingHom x))) (wd w S.e p h l)=0
 rw[c]
 rw[wU,m]
 apply(r.pow 256).mul_right_inj.mp
 rw[mul_zero]
 have k:=congrArg (eval₂RingHom σ (a+y)) g
 simp only[map_zero,map_sum,map_mul,map_pow,coe_eval₂RingHom,u,
   show (256:ℕ)=2^8 by decide,axz σ a y 8 nil] at k
 rw[<- mul_zero ((S.e.eval₂ σ a)^3),<-k]
 simp only[Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 rw[mul_pow,mul_pow]
 have D:=show i.val+(3-i.val)=3 by omega
 have E:=show j.val+(1-j.val)=1 by omega
 generalize (S.e.eval₂ σ a)=v
 have s:v^i.val*v^(3-i.val)=v^3:=by rw[<-pow_add,D]
 have B:(v^(2^8))^j.val*(v^(2^8))^(1-j.val)=v^256:=by rw[<-pow_add,E,<-pow_mul];rfl
 linear_combination (w i j).eval₂ σ (a+y)*(h.eval₂ σ (a+y))^i.val*(l.eval₂ σ y)^j.val *
   (v^256*s-v^3*B)
def u56(e r L:F[X]):Prop:=
 ∀ a b c d f g h i:F[X],
  a^256*e^3+b^256*r*e^2+c^256*r^2*e+d^256*r^3 +
   f^256*L*e^3+g^256*L*r*e^2+h^256*L*r^2*e+i^256*L*r^3=0 ->
  a=0/\b=0/\c=0/\d=0/\f=0/\g=0/\h=0/\i=0
private def wm(e r L a b c d f g h i:F[X]):F[X][X]:=
 C (e^3)*OX a+C (r*e^2)*OX b+C (r^2*e)*OX c+C (r^3)*OX d +
 C (L*e^3)*OX f+C (L*r*e^2)*OX g+C (L*r^2*e)*OX h+C (L*r^3)*OX i
private lemma wQ[PerfectRing F 2]{e r L:F[X]}(l:u56 e r L)
 (a b c d f g h i:F[X])
 (m:(X+C X)^256∣wm e r L a b c d f g h i):
 a=0/\b=0/\c=0/\d=0/\f=0/\g=0/\h=0/\i=0:=by
 have j (t:ℕ):
   residue 256 t a=0/\residue 256 t b=0/\residue 256 t c=0 /\
   residue 256 t d=0/\residue 256 t f=0/\residue 256 t g=0 /\
   residue 256 t h=0/\residue 256 t i=0:=by
  have z:=wE t m
  simp only[wm,wy,eval_add,wD] at z
  obtain⟨a',ha⟩ := wb t a
  obtain⟨b',hb⟩ := wb t b
  obtain⟨c',hc⟩ := wb t c
  obtain⟨d',hd⟩ := wb t d
  obtain⟨f',hf⟩ := wb t f
  obtain⟨g',hg⟩ := wb t g
  obtain⟨h',hh⟩ := wb t h
  obtain⟨i',hi⟩ := wb t i
  rw[ha,hb,hc,hd,hf,hg,hh,hi] at z ⊢
  obtain⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := l a' b' c' d' f' g' h' i' (by
   apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R:=F)))
   linear_combination z)
  simp
 have k (v:F[X])(z: ∀ t,residue 256 t v=0):v=0:=by
  ext n
  simpa using congrArg (fun p:F[X]=>p.coeff n) (z (n%256))
 exact⟨k a (fun t=>(j t).1),k b (fun t=>(j t).2.1),k c (fun t=>(j t).2.2.1),
   k d (fun t=>(j t).2.2.2.1),k f (fun t=>(j t).2.2.2.2.1),
   k g (fun t=>(j t).2.2.2.2.2.1),k h (fun t=>(j t).2.2.2.2.2.2.1),
   k i (fun t=>(j t).2.2.2.2.2.2.2)⟩
private lemma wF{e:F[X]}(w:Fin 4->Fin 2->F[X])(c:agF h)(d:agF l):
 taylorAlgHom X (wd w e p h l)=
 wm e (e*h+p) l
  (w 0 0+w 1 0*h+w 2 0*h^2+w 3 0*h^3+w 0 1*l+w 1 1*h*l+w 2 1*h^2*l+w 3 1*h^3*l)
  (w 1 0+w 3 0*h^2+w 1 1*l+w 3 1*h^2*l)
  (w 2 0+w 3 0*h+w 2 1*l+w 3 1*h*l)
  (w 3 0+w 3 1*l)
  (w 0 1+w 1 1*h+w 2 1*h^2+w 3 1*h^3)
  (w 1 1+w 3 1*h^2) (w 2 1+w 3 1*h) (w 3 1):=by
 have b (v:F[X]):taylorAlgHom X (C v)=C v:=taylor_C _ _
 simp only[wd,map_mul,map_add,map_pow,b,wH,wl _ c,wl _ d,
   Fin.sum_univ_four,Fin.sum_univ_two,Fin.val_zero,Fin.val_one,Fin.val_two,
   show (3:Fin 4).val=3 by rfl,Nat.sub_zero,
   show (3:ℕ)-1=2 by decide,show (3:ℕ)-2=1 by decide,Nat.sub_self,pow_zero,pow_one,mul_one]
 have a (x y:F[X][X]):(x+y)^3=x^3+x^2*y+x*y^2+y^3:=by
  rw[pow_succ,add_pow_char _ _ 2];ring
 simp only[wm,OX,map_add,map_mul,map_pow,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_pow,a,add_pow_char _ _ 2]
 ring_nf
 simp only[show (3:F[X][X])=1 by linear_combination (CharTwo.two_eq_zero (R:=F[X][X])),CharTwo.two_eq_zero,mul_zero,add_zero,zero_add,mul_one]
private lemma wT[PerfectRing F 2]{R:Finset F}(f:Frame S 256 8192 h l p)
 (z:agz S R)(EV:1320 < R.card)(o:S.e.natDegree<=55)(q:p.natDegree<=55)
 (k:u56 S.e (S.e*h+p) l)
 (w:Fin 4->Fin 2->F[X])(r: ∀ i j,(w i j).natDegree<=1155)
 (m:(∑ i,∑ j,w i j*h^i.val*S.U^j.val*(S.e^256)^(1-j.val))=0):
 ∀ i j,w i j=0:=by
 have n:=wo (wd w S.e p h l) ((wG r o q).trans_lt EV)
  (fun x y=>wV f m x (z _ y))
 rw[wF w f.high f.low] at n
 obtain⟨a,b,c,d,u,v,g,i⟩ := wQ k _ _ _ _ _ _ _ _ n
 simp only[i,zero_mul,add_zero] at d v g
 simp only[i,d,v,g,zero_mul,add_zero] at b c u
 simp only[i,d,v,g,b,c,u,zero_mul,add_zero] at a
 intro s t
 fin_cases s<;>fin_cases t<;>first | exact a | exact b | exact c | exact d | exact u | exact v | exact g | exact i
lemma hOT[PerfectRing F 2]{R:Finset F}(f:Frame S 256 8192 h l p)
 (u:agz S R)(s:h.natDegree=8192)(K:12288<=S.U.natDegree)(J:S.U.natDegree<=14080)
 (k:u56 S.e (S.e*h+p) l):
 3*R.card<=4550+S.U.natDegree:=by
 by_cases m:R.card<=1320
 ·omega
 have top:=f.top
 have y:S.e.natDegree<=55:=by omega
 have A:p.natDegree<=55:=by omega
 have o:=f.u4e s oQ 55 oT
 obtain⟨_,_,pu,pv⟩ := f.pack le_rfl
 let B (z:Fin 4×Fin 2×Fin 1156):F[X]:=
   h^z.1.val*S.U^z.2.1.val*(S.e^256)^(1-z.2.1.val)*X^z.2.2.val
 have G (z):GQ S 3 (1*S.ℓ) (3*55+1155) (B z):=by
  have D:GQ S 3 0 (3*55) (h^z.1.val):=by
   have q:=(o.1.pow (3-z.1.val)).mul (o.2.pow z.1.val)
   have g:z.1.val<=3:=by omega
   rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    <- add_mul,Nat.sub_add_cancel g] at q
   exact q
  have E:GQ S 0 (1*S.ℓ) 0 (S.U^z.2.1.val*(S.e^256)^(1-z.2.1.val)):=by
   have q:=(pu.pow z.2.1.val).mul (pv.pow (1-z.2.1.val))
   rw[mul_zero,mul_zero,zero_add,<-add_mul,show z.2.1.val+(1-z.2.1.val)=1 by omega,
     f.len] at q
   rw[f.len]
   exact q
  simpa only[B,add_zero,zero_add,<-mul_assoc] using ((D.mul E).shift z.2.2.val).raise
    (c':=3*55+1155) oT
 have d (z):(B z).natDegree<=24576+1*S.U.natDegree+1155:=by
  have v:(h^z.1.val).natDegree<=24576:=by rw[natDegree_pow,s];omega
  have x:(S.U^z.2.1.val*(S.e^256)^(1-z.2.1.val)).natDegree<=1*S.U.natDegree:=by
   apply natDegree_mul_le.trans
   rw[natDegree_pow,natDegree_pow,natDegree_pow]
   apply(Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree<=S.U.natDegree by omega)) _).trans
   rw[<-add_mul,show z.2.1.val+(1-z.2.1.val)=1 by omega]
  unfold B
  rw[mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add v x)) (by rw[natDegree_X_pow];omega))
 have b (w:Fin 4×Fin 2×Fin 1156->F)(nz:w≠0):
  (∑ z,C (w z)*B z)≠0:=by
  intro g
  let r (i:Fin 4)(j:Fin 2):F[X]:=row (fun t:Fin 1156=>w (i,j,t))
  have n:(∑ i,∑ j,r i j*h^i.val*S.U^j.val*(S.e^256)^(1-j.val))=0:=by
   rw[<-g,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro i _
   rw[Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold r row
   rw[Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro t _
   unfold B
   ring
  have H:=wT f u oT y A k r (fun _ _=>arF _) n
  apply nz
  funext ⟨i,j,t⟩
  exact row_zero (fun t:Fin 1156=>w (i,j,t)) (H i j) t
 have c:(3*55+1155+1)*7 < Fintype.card (Fin 4×Fin 2×Fin 1156):=by
   simp only[Fintype.card_prod,Fintype.card_fin]
   decide
 obtain⟨Q,qn,qd,jS⟩ := atq S B 3 (1*S.ℓ) (3*55+1155) 7 _ G d b
    (by rw[f.len];decide) c
 have a:Pb S ((24576+1*S.U.natDegree+1155)/7):=⟨7,by decide,Q,qn,by omega,jS⟩
 have I:=aju a u
 omega
lemma cx4[PerfectRing F 2]{R:Finset F}(f:Frame S 256 8192 h l p)
 (u:agz S R)(s:h.natDegree=8192)(K:8192<=S.U.natDegree)(J:S.U.natDegree<=14976)
 (k:bhj S.e (S.e*h+p) l):
 8*R.card<=17312+2*S.U.natDegree:=by
 by_cases m:R.card<=1044
 ·omega
 have top:=f.top
 have y:S.e.natDegree<=58:=by omega
 have A:p.natDegree<=58:=by omega
 have o:=f.u4e s oQ 58 oT
 obtain⟨_,_,pu,pv⟩ := f.pack le_rfl
 let B (z:Fin 3×Fin 3×Fin 929):F[X]:=
   h^z.1.val*S.U^z.2.1.val*(S.e^256)^(2-z.2.1.val)*X^z.2.2.val
 have G (z):GQ S 2 (2*S.ℓ) (2*58+928) (B z):=by
  have D:GQ S 2 0 (2*58) (h^z.1.val):=by
   have q:=(o.1.pow (2-z.1.val)).mul (o.2.pow z.1.val)
   have g:z.1.val<=2:=by omega
   rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    <- add_mul,Nat.sub_add_cancel g] at q
   exact q
  have E:GQ S 0 (2*S.ℓ) 0 (S.U^z.2.1.val*(S.e^256)^(2-z.2.1.val)):=by
   have q:=(pu.pow z.2.1.val).mul (pv.pow (2-z.2.1.val))
   rw[mul_zero,mul_zero,zero_add,<-add_mul,show z.2.1.val+(2-z.2.1.val)=2 by omega,
     f.len] at q
   rw[f.len]
   exact q
  simpa only[B,add_zero,zero_add,<-mul_assoc] using ((D.mul E).shift z.2.2.val).raise
    (c':=2*58+928) oT
 have d (z):(B z).natDegree<=16384+2*S.U.natDegree+928:=by
  have v:(h^z.1.val).natDegree<=16384:=by rw[natDegree_pow,s];omega
  have x:(S.U^z.2.1.val*(S.e^256)^(2-z.2.1.val)).natDegree<=2*S.U.natDegree:=by
   apply natDegree_mul_le.trans
   rw[natDegree_pow,natDegree_pow,natDegree_pow]
   apply(Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree<=S.U.natDegree by omega)) _).trans
   rw[<-add_mul,show z.2.1.val+(2-z.2.1.val)=2 by omega]
  unfold B
  rw[mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add v x)) (by rw[natDegree_X_pow];omega))
 have b (w:Fin 3×Fin 3×Fin 929->F)(nz:w≠0):
  (∑ z,C (w z)*B z)≠0:=by
  intro g
  let r (i j:Fin 3):F[X]:=row (fun t:Fin 929=>w (i,j,t))
  have n:(∑ i,∑ j,r i j*h^i.val*S.U^j.val*(S.e^256)^(2-j.val))=0:=by
   rw[<-g,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro i _
   rw[Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold r row
   rw[Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro t _
   unfold B
   ring
  have H:=wz f u oT y A k r (fun _ _=>arF _) n
  apply nz
  funext ⟨i,j,t⟩
  exact row_zero (fun t:Fin 929=>w (i,j,t)) (H i j) t
 have c:(2*58+928+1)*8 < Fintype.card (Fin 3×Fin 3×Fin 929):=by
   simp only[Fintype.card_prod,Fintype.card_fin]
   decide
 obtain⟨Q,qn,qd,jS⟩ := atq S B 2 (2*S.ℓ) (2*58+928) 8 _ G d b
    (by rw[f.len];decide) c
 have a:Pb S ((16384+2*S.U.natDegree+928)/8):=⟨8,by decide,Q,qn,by omega,jS⟩
 have I:=aju a u
 omega
lemma iIN[PerfectRing F 2]{R:Finset F}(f:Frame S 256 8192 h l p)
 (u:agz S R)(s:h.natDegree=8192)(K:8192<=S.U.natDegree)(J:S.U.natDegree<=9856)
 (k:bhj S.e (S.e*h+p) l):
 4*R.card<=8496+S.U.natDegree:=by
 by_cases m:R.card<=1044
 ·omega
 have top:=f.top
 have H:S.e.natDegree<=38:=by omega
 have I:p.natDegree<=38:=by omega
 have o:=f.u4e s oQ 38 oT
 obtain⟨_,_,pu,pv⟩ := f.pack le_rfl
 let B (z:Fin 3×Fin 3×Fin 609):F[X]:=
   h^z.1.val*S.U^z.2.1.val*(S.e^256)^(2-z.2.1.val)*X^z.2.2.val
 have D (z):GQ S 2 (2*S.ℓ) (2*38+608) (B z):=by
  have y:GQ S 2 0 (2*38) (h^z.1.val):=by
   have q:=(o.1.pow (2-z.1.val)).mul (o.2.pow z.1.val)
   have g:z.1.val<=2:=by omega
   rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    <- add_mul,Nat.sub_add_cancel g] at q
   exact q
  have A:GQ S 0 (2*S.ℓ) 0 (S.U^z.2.1.val*(S.e^256)^(2-z.2.1.val)):=by
   have q:=(pu.pow z.2.1.val).mul (pv.pow (2-z.2.1.val))
   rw[mul_zero,mul_zero,zero_add,<-add_mul,show z.2.1.val+(2-z.2.1.val)=2 by omega,
     f.len] at q
   rw[f.len]
   exact q
  simpa only[B,add_zero,zero_add,<-mul_assoc] using ((y.mul A).shift z.2.2.val).raise
    (c':=2*38+608) oT
 have d (z):(B z).natDegree<=16384+2*S.U.natDegree+608:=by
  have v:(h^z.1.val).natDegree<=16384:=by rw[natDegree_pow,s];omega
  have x:(S.U^z.2.1.val*(S.e^256)^(2-z.2.1.val)).natDegree<=2*S.U.natDegree:=by
   apply natDegree_mul_le.trans
   rw[natDegree_pow,natDegree_pow,natDegree_pow]
   apply(Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree<=S.U.natDegree by omega)) _).trans
   rw[<-add_mul,show z.2.1.val+(2-z.2.1.val)=2 by omega]
  unfold B
  rw[mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add v x)) (by rw[natDegree_X_pow];omega))
 have b (w:Fin 3×Fin 3×Fin 609->F)(nz:w≠0):
  (∑ z,C (w z)*B z)≠0:=by
  intro g
  let r (i j:Fin 3):F[X]:=row (fun t:Fin 609=>w (i,j,t))
  have n:(∑ i,∑ j,r i j*h^i.val*S.U^j.val*(S.e^256)^(2-j.val))=0:=by
   rw[<-g,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro i _
   rw[Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold r row
   rw[Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro t _
   unfold B
   ring
  have E:=wz f u oT oT oT k r (fun _ _=>(arF _).trans oQ) n
  apply nz
  funext ⟨i,j,t⟩
  exact row_zero (fun t:Fin 609=>w (i,j,t)) (E i j) t
 have c:(2*38+608+1)*8 < Fintype.card (Fin 3×Fin 3×Fin 609):=by
   simp only[Fintype.card_prod,Fintype.card_fin]
   decide
 obtain⟨Q,qn,qd,jS⟩ := atq S B 2 (2*S.ℓ) (2*38+608) 8 _ D d b
    (by rw[f.len];decide) c
 have a:Pb S ((16384+2*S.U.natDegree+608)/8):=⟨8,by decide,Q,qn,by omega,jS⟩
 have G:=aju a u
 omega
lemma dIa[PerfectRing F 2]{R:Finset F}(f:Frame S 256 8192 h l p)
 (u:agz S R)(s:h.natDegree=8192)(K:12288<=S.U.natDegree)(J:S.U.natDegree<=14080)
 (k:u56 S.e (S.e*h+p) l):
 7*R.card<=25731+S.U.natDegree:=by
 by_cases m:R.card<=1320
 ·omega
 have top:=f.top
 have y:S.e.natDegree<=55:=by omega
 have A:p.natDegree<=55:=by omega
 have o:=f.u4e s oQ 55 oT
 obtain⟨_,_,pu,pv⟩ := f.pack le_rfl
 let B (z:Fin 4×Fin 2×Fin 1156):F[X]:=
   h^z.1.val*S.U^z.2.1.val*(S.e^256)^(1-z.2.1.val)*X^z.2.2.val
 have G (z):GQ S 3 (1*S.ℓ) (3*55+1155) (B z):=by
  have D:GQ S 3 0 (3*55) (h^z.1.val):=by
   have q:=(o.1.pow (3-z.1.val)).mul (o.2.pow z.1.val)
   have g:z.1.val<=3:=by omega
   rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    <- add_mul,Nat.sub_add_cancel g] at q
   exact q
  have E:GQ S 0 (1*S.ℓ) 0 (S.U^z.2.1.val*(S.e^256)^(1-z.2.1.val)):=by
   have q:=(pu.pow z.2.1.val).mul (pv.pow (1-z.2.1.val))
   rw[mul_zero,mul_zero,zero_add,<-add_mul,show z.2.1.val+(1-z.2.1.val)=1 by omega,
     f.len] at q
   rw[f.len]
   exact q
  simpa only[B,add_zero,zero_add,<-mul_assoc] using ((D.mul E).shift z.2.2.val).raise
    (c':=3*55+1155) oT
 have d (z):(B z).natDegree<=24576+1*S.U.natDegree+1155:=by
  have v:(h^z.1.val).natDegree<=24576:=by rw[natDegree_pow,s];omega
  have x:(S.U^z.2.1.val*(S.e^256)^(1-z.2.1.val)).natDegree<=1*S.U.natDegree:=by
   apply natDegree_mul_le.trans
   rw[natDegree_pow,natDegree_pow,natDegree_pow]
   apply(Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree<=S.U.natDegree by omega)) _).trans
   rw[<-add_mul,show z.2.1.val+(1-z.2.1.val)=1 by omega]
  unfold B
  rw[mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add v x)) (by rw[natDegree_X_pow];omega))
 have b (w:Fin 4×Fin 2×Fin 1156->F)(nz:w≠0):
  (∑ z,C (w z)*B z)≠0:=by
  intro g
  let r (i:Fin 4)(j:Fin 2):F[X]:=row (fun t:Fin 1156=>w (i,j,t))
  have n:(∑ i,∑ j,r i j*h^i.val*S.U^j.val*(S.e^256)^(1-j.val))=0:=by
   rw[<-g,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro i _
   rw[Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold r row
   rw[Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro t _
   unfold B
   ring
  have H:=wT f u oT y A k r (fun _ _=>arF _) n
  apply nz
  funext ⟨i,j,t⟩
  exact row_zero (fun t:Fin 1156=>w (i,j,t)) (H i j) t
 have c:(3*55+1155+1)*7 < Fintype.card (Fin 4×Fin 2×Fin 1156):=by
   simp only[Fintype.card_prod,Fintype.card_fin]
   decide
 obtain⟨Q,qn,qd,jS⟩ := atq S B 3 (1*S.ℓ) (3*55+1155) 7 _ G d b
    (by rw[f.len];decide) c
 have a:Pb S ((24576+1*S.U.natDegree+1155)/7):=⟨7,by decide,Q,qn,by omega,jS⟩
 have I:=aju a u
 omega
private lemma wZ[PerfectRing F 2]{R:Finset F}(f:Frame S 256 8192 h l p)
 (z:agz S R)(c:ℕ)(EV:18*c < R.card)(o:S.e.natDegree<=c)(q:p.natDegree<=c)
 (k:bhj S.e (S.e*h+p) l)
 (w:Fin 3->Fin 3->F[X])(r: ∀ i j,(w i j).natDegree<=16*c)
 (m:(∑ i,∑ j,w i j*h^i.val*S.U^j.val*(S.e^256)^(2-j.val))=0):
 ∀ i j,w i j=0:=by
 have n:=wo (wc w S.e p h l) ((wv r o q).trans_lt oT)
  (fun x y=>wM f m x (z _ y))
 rw[ww w f.high f.low] at n
 obtain⟨a,b,c0,d,u,v,g,i,j⟩ := wR k _ _ _ _ _ _ _ _ _ n
 simp only[u,v,i,j,zero_mul,add_zero] at b c0 d g
 simp only[u,v,i,j,b,c0,d,g,zero_mul,add_zero] at a
 intro s t
 fin_cases s<;>fin_cases t<;>first | exact a | exact b | exact c0 | exact d | exact u | exact v | exact g | exact i | exact j
lemma bF8[PerfectRing F 2]{R:Finset F}(f:Frame S 256 8192 h l p)
 (v:agz S R)(u:h.natDegree=8192)
 (n:bhj S.e (S.e*h+p) l):
 128*R.card<=262144+33*S.U.natDegree:=by
 let c:=S.U.natDegree/256
 by_cases b:R.card<=18*c
 ·unfold c at b;omega
 have top:=f.top
 have D:S.e.natDegree<=c:=by unfold c;omega
 have E:p.natDegree<=c:=by unfold c;omega
 have s:=f.u4e u oQ c oT
 obtain⟨_,_,pu,pv⟩ := f.pack le_rfl
 let B (z:Fin 3×Fin 3×Fin (16*c+1)):F[X]:=
   h^z.1.val*S.U^z.2.1.val*(S.e^256)^(2-z.2.1.val)*X^z.2.2.val
 have I (z):GQ S 2 (2*S.ℓ) (2*c+16*c) (B z):=by
  have G:GQ S 2 0 (2*c) (h^z.1.val):=by
   have q:=(s.1.pow (2-z.1.val)).mul (s.2.pow z.1.val)
   have m:z.1.val<=2:=by omega
   rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    <- add_mul,Nat.sub_add_cancel m] at q
   exact q
  have H:GQ S 0 (2*S.ℓ) 0 (S.U^z.2.1.val*(S.e^256)^(2-z.2.1.val)):=by
   have q:=(pu.pow z.2.1.val).mul (pv.pow (2-z.2.1.val))
   rw[mul_zero,mul_zero,zero_add,<-add_mul,show z.2.1.val+(2-z.2.1.val)=2 by omega,
     f.len] at q
   rw[f.len]
   exact q
  simpa only[B,add_zero,zero_add,<-mul_assoc] using ((G.mul H).shift z.2.2.val).raise
    (c':=2*c+16*c) oT
 have k (z):(B z).natDegree<=16384+2*S.U.natDegree+16*c:=by
  have y:(h^z.1.val).natDegree<=16384:=by rw[natDegree_pow,u];omega
  have A:(S.U^z.2.1.val*(S.e^256)^(2-z.2.1.val)).natDegree<=2*S.U.natDegree:=by
   apply natDegree_mul_le.trans
   rw[natDegree_pow,natDegree_pow,natDegree_pow]
   apply(Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree<=S.U.natDegree by omega)) _).trans
   rw[<-add_mul,show z.2.1.val+(2-z.2.1.val)=2 by omega]
  unfold B
  rw[mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add y A)) (by rw[natDegree_X_pow];omega))
 have d (w:Fin 3×Fin 3×Fin (16*c+1)->F)(nz:w≠0):
  (∑ z,C (w z)*B z)≠0:=by
  intro m
  let r (i j:Fin 3):F[X]:=row (fun t:Fin (16*c+1)=>w (i,j,t))
  have o:(∑ i,∑ j,r i j*h^i.val*S.U^j.val*(S.e^256)^(2-j.val))=0:=by
   rw[<-m,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro i _
   rw[Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold r row
   rw[Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro t _
   unfold B
   ring
  have J:=wZ f v c oT D E n r (fun _ _=>arF _) o
  apply nz
  funext ⟨i,j,t⟩
  exact row_zero (fun t:Fin (16*c+1)=>w (i,j,t)) (J i j) t
 have g:(2*c+16*c+1)*8 < Fintype.card (Fin 3×Fin 3×Fin (16*c+1)):=by
   simp only[Fintype.card_prod,Fintype.card_fin]
   omega
 obtain⟨Q,qn,qd,jS⟩ := atq S B 2 (2*S.ℓ) (2*c+16*c) 8 _ I k d
    (by rw[f.len];decide) g
 have a:Pb S ((16384+2*S.U.natDegree+16*c)/8):=⟨8,by decide,Q,qn,by omega,jS⟩
 have x:=aju a v
 unfold c at x;omega
private lemma uc[PerfectRing F 2]{R:Finset F}(f:Frame S 256 8192 h l p)
 (z:agz S R)(c:ℕ)(EV:24*c < R.card)(o:S.e.natDegree<=c)(q:p.natDegree<=c)
 (k:u56 S.e (S.e*h+p) l)
 (w:Fin 4->Fin 2->F[X])(r: ∀ i j,(w i j).natDegree<=21*c)
 (m:(∑ i,∑ j,w i j*h^i.val*S.U^j.val*(S.e^256)^(1-j.val))=0):
 ∀ i j,w i j=0:=by
 have n:=wo (wd w S.e p h l) ((wG r o q).trans_lt oT)
  (fun x y=>wV f m x (z _ y))
 rw[wF w f.high f.low] at n
 obtain⟨a,b,c0,d,u,v,g,i⟩ := wQ k _ _ _ _ _ _ _ _ n
 simp only[i,zero_mul,add_zero] at d v g
 simp only[i,d,v,g,zero_mul,add_zero] at b c0 u
 simp only[i,d,v,g,b,c0,u,zero_mul,add_zero] at a
 intro s t
 fin_cases s<;>fin_cases t<;>first | exact a | exact b | exact c0 | exact d | exact u | exact v | exact g | exact i
lemma dx9[PerfectRing F 2]{R:Finset F}(f:Frame S 256 8192 h l p)
 (v:agz S R)(u:h.natDegree=8192)
 (n:u56 S.e (S.e*h+p) l):
 1792*R.card<=6291456+277*S.U.natDegree:=by
 let c:=S.U.natDegree/256
 by_cases b:R.card<=24*c
 ·unfold c at b;omega
 have top:=f.top
 have D:S.e.natDegree<=c:=by unfold c;omega
 have E:p.natDegree<=c:=by unfold c;omega
 have s:=f.u4e u oQ c oT
 obtain⟨_,_,pu,pv⟩ := f.pack le_rfl
 let B (z:Fin 4×Fin 2×Fin (21*c+1)):F[X]:=
   h^z.1.val*S.U^z.2.1.val*(S.e^256)^(1-z.2.1.val)*X^z.2.2.val
 have I (z):GQ S 3 (1*S.ℓ) (3*c+21*c) (B z):=by
  have G:GQ S 3 0 (3*c) (h^z.1.val):=by
   have q:=(s.1.pow (3-z.1.val)).mul (s.2.pow z.1.val)
   have m:z.1.val<=3:=by omega
   rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    <- add_mul,Nat.sub_add_cancel m] at q
   exact q
  have H:GQ S 0 (1*S.ℓ) 0 (S.U^z.2.1.val*(S.e^256)^(1-z.2.1.val)):=by
   have q:=(pu.pow z.2.1.val).mul (pv.pow (1-z.2.1.val))
   rw[mul_zero,mul_zero,zero_add,<-add_mul,show z.2.1.val+(1-z.2.1.val)=1 by omega,
     f.len] at q
   rw[f.len]
   exact q
  simpa only[B,add_zero,zero_add,<-mul_assoc] using ((G.mul H).shift z.2.2.val).raise
    (c':=3*c+21*c) oT
 have k (z):(B z).natDegree<=24576+1*S.U.natDegree+21*c:=by
  have y:(h^z.1.val).natDegree<=24576:=by rw[natDegree_pow,u];omega
  have A:(S.U^z.2.1.val*(S.e^256)^(1-z.2.1.val)).natDegree<=1*S.U.natDegree:=by
   apply natDegree_mul_le.trans
   rw[natDegree_pow,natDegree_pow,natDegree_pow]
   apply(Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree<=S.U.natDegree by omega)) _).trans
   rw[<-add_mul,show z.2.1.val+(1-z.2.1.val)=1 by omega]
  unfold B
  rw[mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add y A)) (by rw[natDegree_X_pow];omega))
 have d (w:Fin 4×Fin 2×Fin (21*c+1)->F)(nz:w≠0):
  (∑ z,C (w z)*B z)≠0:=by
  intro m
  let r (i:Fin 4)(j:Fin 2):F[X]:=row (fun t:Fin (21*c+1)=>w (i,j,t))
  have o:(∑ i,∑ j,r i j*h^i.val*S.U^j.val*(S.e^256)^(1-j.val))=0:=by
   rw[<-m,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro i _
   rw[Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold r row
   rw[Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro t _
   unfold B
   ring
  have J:=uc f v c oT D E n r (fun _ _=>arF _) o
  apply nz
  funext ⟨i,j,t⟩
  exact row_zero (fun t:Fin (21*c+1)=>w (i,j,t)) (J i j) t
 have g:(3*c+21*c+1)*7 < Fintype.card (Fin 4×Fin 2×Fin (21*c+1)):=by
   simp only[Fintype.card_prod,Fintype.card_fin]
   omega
 obtain⟨Q,qn,qd,jS⟩ := atq S B 3 (1*S.ℓ) (3*c+21*c) 7 _ I k d
    (by rw[f.len];decide) g
 have a:Pb S ((24576+1*S.U.natDegree+21*c)/7):=⟨7,by decide,Q,qn,by omega,jS⟩
 have x:=aju a v
 unfold c at x;omega
private lemma wa[PerfectRing F 2](i:ℕ)(p:F[X]):
    ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>
    obtain⟨a,ea⟩ := hp
    obtain⟨b,eb⟩ := hq
    exact⟨a+b,by rw[residue_add,ea,eb,show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
  | monomial n c=>
    by_cases e:n % 128=i
    · have h:residue 128 i (monomial n c)=monomial n c:=by
        ext j
        by_cases k:n=j
        ·subst j;simp[coeff_residue,e]
        ·simp[coeff_residue,coeff_monomial,k]
      let z:=((frobeniusEquiv F 2).symm^[7]) c
      have d:z^128=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 7
      refine⟨C z*Polynomial.X^(n/128), ?_⟩
      rw[h, <- C_mul_X_pow_eq_monomial,mul_pow, <- map_pow,d, <- pow_mul,mul_left_comm, <- pow_add,
        show i+n/128*128=n by omega]
    · refine⟨0, ?_⟩
      rw[zero_pow (by decide:(128:ℕ)≠0),mul_zero]
      ext j
      by_cases k:n=j
      ·subst j;simp[coeff_residue,e]
      ·simp[coeff_residue,coeff_monomial,k]
private def we(i:ℕ)(p:F[X][X]):F[X][X]:=
 AddMonoidAlgebra.ofCoeff (p.coeff.filter (fun n=>n % 128=i))
private lemma ws(i:ℕ)(p:F[X][X])(n:ℕ):
  (we i p).coeff n=if n % 128=i then p.coeff n else 0:=by
 rw[we,AddMonoidAlgebra.coeff_ofCoeff,Finsupp.filter_apply]
private lemma wp(i:ℕ)(p q:F[X][X]):
  we i (p+q)=we i p+we i q:=by
 ext n;simp only[ws,coeff_add];split_ifs<;>simp
private lemma wO(i:ℕ)(a:F[X])(p:F[X][X]):
  we i (C a*p)=C a*we i p:=by
 ext n;simp only[ws,coeff_C_mul];split_ifs<;>simp
private lemma ue(i:ℕ)(p:F[X][X]):
  we i (X^128*p)=X^128*we i p:=by
 ext n;simp only[ws,coeff_X_pow_mul'];split_ifs<;>simp<;>omega
private lemma wu(i:ℕ){p:F[X][X]}(a:(X+C X)^128∣p):
    (we i p).eval X=0:=by
  obtain⟨v,rfl⟩ := a
  rw[show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,show (2:ℕ)^7=128 by decide,
    add_mul, <- map_pow,wp,ue,wO]
  simp[CharTwo.add_self_eq_zero]
private lemma wt(i:ℕ)(p a:F[X]):
  (we i (C a*OX p)).eval X=a*residue 128 i p:=by
 have b:we i (OX p)=OX (residue 128 i p):=by
  ext n;simp only[ws,OX,coeff_map,coeff_residue];split_ifs<;>simp
 rw[wO,b,eval_mul,eval_C,OX,eval_map,eval₂_C_X]
private lemma wq{R:Finset F}(P:F[X][X])
    (a:(Bivariate.swap P).natDegree < R.card)
    (zero: ∀ x∈R,X^128∣P.map (evalRingHom x)):
    (X+C X)^128∣taylorAlgHom X P:=by
  have u:X^128∣P:=by
    apply X_pow_dvd_iff.mpr
    intro j c
    apply bms _ R
    · apply lt_of_le_of_lt _ a
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i b
      rw[<- wL,coeff_eq_zero_of_natDegree_lt b,coeff_zero]
    · intro x d
      have h:=X_pow_dvd_iff.mp (zero x d) j c
      simpa using h
  simpa using _root_.map_dvd (taylorAlgHom X) u
private lemma w0{w:Fin 3->Fin 3->F[X]}(f:Frame S 128 16384 h l p)
  (g:(∑ i, ∑ j,w i j*h^i.val*S.U^j.val*(S.e^128)^(2-j.val))=0)
  (x:F)(d:S.J.eval x=0/\S.U.eval x=0/\S.e.eval x≠0):
  X^128∣(wc w S.e p h l).map (evalRingHom x):=by
 let I:=Ideal.span ({(X:F[X])^128}:Set F[X])
 let A:=F[X] ⧸ I
 let q:F[X] →+* A:=Ideal.Quotient.mk I
 rw[<- Ideal.mem_span_singleton, <- Ideal.Quotient.eq_zero_iff_mem]
 change q _=0
 rcases subsingleton_or_nontrivial A with G | o
 ·exact Subsingleton.elim _ _
 letI:Nontrivial A:=o
 let σ:F →+* A:=q.comp C
 let y:=q X
 let a:=σ x
 haveI:CharP A 2:=charP_of_injective_ringHom σ.injective 2
 have nil:y^(2^7)=0:=by
  unfold y;rw[<- map_pow]
  exact(Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have b (t:F[X]):t.eval₂ σ a=σ (t.eval x):=eval₂_at_apply _ _
 have r:IsUnit (S.e.eval₂ σ a):=by rw[b];exact(isUnit_iff_ne_zero.mpr d.2.2).map σ
 have n:S.e.eval₂ σ a*h.eval₂ σ a=p.eval₂ σ a:=by
  have z:S.J.eval₂ σ a=0:=by rw[b,d.1,map_zero]
  rw[f.ej,eval₂_add,eval₂_mul,mul_comm] at z
  simpa only[CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
 have m:S.e.eval₂ σ a*h.eval₂ σ y+p.eval₂ σ a=S.e.eval₂ σ a*h.eval₂ σ (a+y):=by
  rw[f.high A σ a y, <- n,mul_add,add_comm]
 have u:S.U.eval₂ σ (a+y)=l.eval₂ σ y*(S.e.eval₂ σ a)^128:=by
  have z:S.U.eval₂ σ a=0:=by rw[b,d.2.1,map_zero]
  rw[f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow] at z
  rw[f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,f.low A σ a y,
   show (128:ℕ)=2^7 by decide,axz σ a y 7 nil,axz σ a y 7 nil]
  linear_combination z
 have c:(q.comp (mapRingHom (evalRingHom x)))=(see σ y a):=by
  ext<;>simp[see,σ,a,y]
 change (q.comp (mapRingHom (evalRingHom x))) (wc w S.e p h l)=0
 rw[c,wC,m]
 apply(r.pow 256).mul_right_inj.mp
 rw[mul_zero]
 have k:=congrArg (eval₂RingHom σ (a+y)) g
 simp only[map_zero,map_sum,map_mul,map_pow,coe_eval₂RingHom,u,
  show (128:ℕ)=2^7 by decide,axz σ a y 7 nil] at k
 rw[<- mul_zero ((S.e.eval₂ σ a)^2), <- k]
 simp only[Finset.mul_sum]
 apply Finset.sum_congr rfl;intro i _
 apply Finset.sum_congr rfl;intro j _
 rw[mul_pow,mul_pow]
 have D:=show i.val+(2-i.val)=2 by omega
 have E:=show j.val+(2-j.val)=2 by omega
 generalize (S.e.eval₂ σ a)=v
 have s:v^i.val*v^(2-i.val)=v^2:=by rw[<- pow_add,D]
 have B:(v^(2^7))^j.val*(v^(2^7))^(2-j.val)=v^256:=by
  rw[<- pow_add,E, <- pow_mul];rfl
 linear_combination (w i j).eval₂ σ (a+y)*(h.eval₂ σ (a+y))^i.val*(l.eval₂ σ y)^j.val *
  (v^256*s-v^2*B)
def bXn(e r L:F[X]):Prop:=
 ∀ a b c d f g h i j:F[X],
  a^128*e^2+b^128*r*e+c^128*r^2+d^128*L*e^2+f^128*L*r*e +
   g^128*L*r^2+h^128*L^2*e^2+i^128*L^2*r*e+j^128*L^2*r^2=0 ->
  a=0/\b=0/\c=0/\d=0/\f=0/\g=0/\h=0/\i=0/\j=0
private lemma ua[PerfectRing F 2]{e r L:F[X]}(m:bXn e r L)
    (a b c d f g h i j:F[X])
    (o:(X+C X)^128∣wi e r L a b c d f g h i j):
    a=0/\b=0/\c=0/\d=0/\f=0/\g=0/\h=0/\i=0/\j=0:=by
  have k (t:ℕ):
      residue 128 t a=0/\residue 128 t b=0/\residue 128 t c=0 /\
      residue 128 t d=0/\residue 128 t f=0/\residue 128 t g=0 /\
      residue 128 t h=0/\residue 128 t i=0/\residue 128 t j=0:=by
    have z:=wu t o
    simp only[wi,wp,eval_add,wt] at z
    obtain⟨a',ha⟩ := wa t a
    obtain⟨b',hb⟩ := wa t b
    obtain⟨c',hc⟩ := wa t c
    obtain⟨d',hd⟩ := wa t d
    obtain⟨f',hf⟩ := wa t f
    obtain⟨g',hg⟩ := wa t g
    obtain⟨h',hh⟩ := wa t h
    obtain⟨i',hi⟩ := wa t i
    obtain⟨j',hj⟩ := wa t j
    rw[ha,hb,hc,hd,hf,hg,hh,hi,hj] at z ⊢
    obtain⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := m a' b' c' d' f' g' h' i' j' (by
      apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R:=F)))
      linear_combination z)
    simp
  have l (v:F[X])(z: ∀ t,residue 128 t v=0):v=0:=by
    ext n;simpa using congrArg (fun p:F[X]=>p.coeff n) (z (n % 128))
  exact⟨l a (fun t=>(k t).1),l b (fun t=>(k t).2.1),l c (fun t=>(k t).2.2.1),
    l d (fun t=>(k t).2.2.2.1),l f (fun t=>(k t).2.2.2.2.1),
    l g (fun t=>(k t).2.2.2.2.2.1),l h (fun t=>(k t).2.2.2.2.2.2.1),
    l i (fun t=>(k t).2.2.2.2.2.2.2.1),l j (fun t=>(k t).2.2.2.2.2.2.2.2)⟩
private lemma wY[PerfectRing F 2]{R:Finset F}(f:Frame S 128 16384 h l p)
    (z:agz S R)(c:ℕ)(EV:18*c < R.card)(o:S.e.natDegree<=c)(q:p.natDegree<=c)
    (k:bXn S.e (S.e*h+p) l)
    (w:Fin 3->Fin 3->F[X])(r: ∀ i j,(w i j).natDegree<=16*c)
    (m:(∑ i, ∑ j,w i j*h^i.val*S.U^j.val*(S.e^128)^(2-j.val))=0):
    ∀ i j,w i j=0:=by
  have n:=wq (wc w S.e p h l) ((wv r o q).trans_lt oT)
    (fun x y=>w0 f m x (z _ y))
  rw[ww w f.high f.low] at n
  obtain⟨a,b,c0,d,u,v,g,i,j⟩ := ua k _ _ _ _ _ _ _ _ _ n
  simp only[u,v,i,j,zero_mul,add_zero] at b c0 d g
  simp only[u,v,i,j,b,c0,d,g,zero_mul,add_zero] at a
  intro s t
  fin_cases s<;>fin_cases t<;>first | exact a | exact b | exact c0 | exact d | exact u | exact v | exact g | exact i | exact j
lemma bOu[PerfectRing F 2]{R:Finset F}(f:Frame S 128 16384 h l p)
    (v:agz S R)(u:h.natDegree=16384)
    (n:bXn S.e (S.e*h+p) l):
    64*R.card<=262144+17*S.U.natDegree:=by
  let c:=S.U.natDegree/128
  by_cases b:R.card<=18*c
  ·unfold c at b;omega
  have top:=f.top
  have D:S.e.natDegree<=c:=by unfold c;omega
  have E:p.natDegree<=c:=by unfold c;omega
  have s:=f.u4e u oQ c oT
  obtain⟨_,_,pu,pv⟩ := f.pack le_rfl
  let B (z:Fin 3×Fin 3×Fin (16*c+1)):F[X]:=
    h^z.1.val*S.U^z.2.1.val*(S.e^128)^(2-z.2.1.val)*X^z.2.2.val
  have I (z):GQ S 2 (2*S.ℓ) (2*c+16*c) (B z):=by
    have G:GQ S 2 0 (2*c) (h^z.1.val):=by
      have q:=(s.1.pow (2-z.1.val)).mul (s.2.pow z.1.val)
      have m:z.1.val<=2:=by omega
      rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
        <- add_mul,Nat.sub_add_cancel m] at q
      exact q
    have H:GQ S 0 (2*S.ℓ) 0 (S.U^z.2.1.val*(S.e^128)^(2-z.2.1.val)):=by
      have q:=(pu.pow z.2.1.val).mul (pv.pow (2-z.2.1.val))
      rw[mul_zero,mul_zero,zero_add, <- add_mul,show z.2.1.val+(2-z.2.1.val)=2 by omega,
        f.len] at q
      rw[f.len];exact q
    simpa only[B,add_zero,zero_add, <- mul_assoc] using ((G.mul H).shift z.2.2.val).raise
      (c':=2*c+16*c) oT
  have k (z):(B z).natDegree<=32768+2*S.U.natDegree+16*c:=by
    have y:(h^z.1.val).natDegree<=32768:=by rw[natDegree_pow,u];omega
    have A:(S.U^z.2.1.val*(S.e^128)^(2-z.2.1.val)).natDegree<=2*S.U.natDegree:=by
      apply natDegree_mul_le.trans
      rw[natDegree_pow,natDegree_pow,natDegree_pow]
      apply(Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 128*S.e.natDegree<=S.U.natDegree by omega)) _).trans
      rw[<- add_mul,show z.2.1.val+(2-z.2.1.val)=2 by omega]
    unfold B
    rw[mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
    exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add y A)) (by rw[natDegree_X_pow];omega))
  have d (w:Fin 3×Fin 3×Fin (16*c+1)->F)(nz:w≠0):
      (∑ z,C (w z)*B z)≠0:=by
    intro m
    let r (i j:Fin 3):F[X]:=row (fun t:Fin (16*c+1)=>w (i,j,t))
    have o:(∑ i, ∑ j,r i j*h^i.val*S.U^j.val*(S.e^128)^(2-j.val))=0:=by
      rw[<- m,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl;intro i _
      rw[Fintype.sum_prod_type]
      apply Finset.sum_congr rfl;intro j _
      unfold r row
      rw[Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl;intro t _
      unfold B;ring
    have J:=wY f v c oT D E n r (fun _ _=>arF _) o
    apply nz;funext ⟨i,j,t⟩
    exact row_zero (fun t:Fin (16*c+1)=>w (i,j,t)) (J i j) t
  have g:(2*c+16*c+1)*8 < Fintype.card (Fin 3×Fin 3×Fin (16*c+1)):=by
    simp only[Fintype.card_prod,Fintype.card_fin];omega
  obtain⟨Q,qn,qd,jS⟩ := atq S B 2 (2*S.ℓ) (2*c+16*c) 8 _ I k d
    (by rw[f.len];decide) g
  have a:Pb S ((32768+2*S.U.natDegree+16*c)/8):=⟨8,by decide,Q,qn,by omega,jS⟩
  have x:=aju a v
  unfold c at x;omega
private lemma ud{w:Fin 4->Fin 2->F[X]}(f:Frame S 128 16384 h l p)
  (g:(∑ i, ∑ j,w i j*h^i.val*S.U^j.val*(S.e^128)^(1-j.val))=0)
  (x:F)(d:S.J.eval x=0/\S.U.eval x=0/\S.e.eval x≠0):
  X^128∣(wd w S.e p h l).map (evalRingHom x):=by
 let I:=Ideal.span ({(X:F[X])^128}:Set F[X])
 let A:=F[X] ⧸ I
 let q:F[X] →+* A:=Ideal.Quotient.mk I
 rw[<- Ideal.mem_span_singleton, <- Ideal.Quotient.eq_zero_iff_mem]
 change q _=0
 rcases subsingleton_or_nontrivial A with G | o
 ·exact Subsingleton.elim _ _
 letI:Nontrivial A:=o
 let σ:F →+* A:=q.comp C
 let y:=q X
 let a:=σ x
 haveI:CharP A 2:=charP_of_injective_ringHom σ.injective 2
 have nil:y^(2^7)=0:=by
  unfold y;rw[<- map_pow]
  exact(Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have b (t:F[X]):t.eval₂ σ a=σ (t.eval x):=eval₂_at_apply _ _
 have r:IsUnit (S.e.eval₂ σ a):=by rw[b];exact(isUnit_iff_ne_zero.mpr d.2.2).map σ
 have n:S.e.eval₂ σ a*h.eval₂ σ a=p.eval₂ σ a:=by
  have z:S.J.eval₂ σ a=0:=by rw[b,d.1,map_zero]
  rw[f.ej,eval₂_add,eval₂_mul,mul_comm] at z
  simpa only[CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
 have m:S.e.eval₂ σ a*h.eval₂ σ y+p.eval₂ σ a=S.e.eval₂ σ a*h.eval₂ σ (a+y):=by
  rw[f.high A σ a y, <- n,mul_add,add_comm]
 have u:S.U.eval₂ σ (a+y)=l.eval₂ σ y*(S.e.eval₂ σ a)^128:=by
  have z:S.U.eval₂ σ a=0:=by rw[b,d.2.1,map_zero]
  rw[f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow] at z
  rw[f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,f.low A σ a y,
   show (128:ℕ)=2^7 by decide,axz σ a y 7 nil,axz σ a y 7 nil]
  linear_combination z
 have c:(q.comp (mapRingHom (evalRingHom x)))=(see σ y a):=by
  ext<;>simp[see,σ,a,y]
 change (q.comp (mapRingHom (evalRingHom x))) (wd w S.e p h l)=0
 rw[c,wU,m]
 apply(r.pow 128).mul_right_inj.mp
 rw[mul_zero]
 have k:=congrArg (eval₂RingHom σ (a+y)) g
 simp only[map_zero,map_sum,map_mul,map_pow,coe_eval₂RingHom,u,
  show (128:ℕ)=2^7 by decide,axz σ a y 7 nil] at k
 rw[<- mul_zero ((S.e.eval₂ σ a)^3), <- k]
 simp only[Finset.mul_sum]
 apply Finset.sum_congr rfl;intro i _
 apply Finset.sum_congr rfl;intro j _
 rw[mul_pow,mul_pow]
 have D:=show i.val+(3-i.val)=3 by omega
 have E:=show j.val+(1-j.val)=1 by omega
 generalize (S.e.eval₂ σ a)=v
 have s:v^i.val*v^(3-i.val)=v^3:=by rw[<- pow_add,D]
 have B:(v^(2^7))^j.val*(v^(2^7))^(1-j.val)=v^128:=by
  rw[<- pow_add,E, <- pow_mul];rfl
 linear_combination (w i j).eval₂ σ (a+y)*(h.eval₂ σ (a+y))^i.val*(l.eval₂ σ y)^j.val *
  (v^128*s-v^3*B)
def ey9(e r L:F[X]):Prop:=
 ∀ a b c d f g h i:F[X],
  a^128*e^3+b^128*r*e^2+c^128*r^2*e+d^128*r^3 +
   f^128*L*e^3+g^128*L*r*e^2+h^128*L*r^2*e+i^128*L*r^3=0 ->
  a=0/\b=0/\c=0/\d=0/\f=0/\g=0/\h=0/\i=0
private lemma w5[PerfectRing F 2]{e r L:F[X]}(l:ey9 e r L)
    (a b c d f g h i:F[X])
    (m:(X+C X)^128∣wm e r L a b c d f g h i):
    a=0/\b=0/\c=0/\d=0/\f=0/\g=0/\h=0/\i=0:=by
  have j (t:ℕ):
      residue 128 t a=0/\residue 128 t b=0/\residue 128 t c=0 /\
      residue 128 t d=0/\residue 128 t f=0/\residue 128 t g=0 /\
      residue 128 t h=0/\residue 128 t i=0:=by
    have z:=wu t m
    simp only[wm,wp,eval_add,wt] at z
    obtain⟨a',ha⟩ := wa t a
    obtain⟨b',hb⟩ := wa t b
    obtain⟨c',hc⟩ := wa t c
    obtain⟨d',hd⟩ := wa t d
    obtain⟨f',hf⟩ := wa t f
    obtain⟨g',hg⟩ := wa t g
    obtain⟨h',hh⟩ := wa t h
    obtain⟨i',hi⟩ := wa t i
    rw[ha,hb,hc,hd,hf,hg,hh,hi] at z ⊢
    obtain⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := l a' b' c' d' f' g' h' i' (by
      apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R:=F)))
      linear_combination z)
    simp
  have k (v:F[X])(z: ∀ t,residue 128 t v=0):v=0:=by
    ext n;simpa using congrArg (fun p:F[X]=>p.coeff n) (z (n % 128))
  exact⟨k a (fun t=>(j t).1),k b (fun t=>(j t).2.1),k c (fun t=>(j t).2.2.1),
    k d (fun t=>(j t).2.2.2.1),k f (fun t=>(j t).2.2.2.2.1),
    k g (fun t=>(j t).2.2.2.2.2.1),k h (fun t=>(j t).2.2.2.2.2.2.1),
    k i (fun t=>(j t).2.2.2.2.2.2.2)⟩
private lemma ub[PerfectRing F 2]{R:Finset F}(f:Frame S 128 16384 h l p)
    (z:agz S R)(c:ℕ)(EV:24*c < R.card)(o:S.e.natDegree<=c)(q:p.natDegree<=c)
    (k:ey9 S.e (S.e*h+p) l)
    (w:Fin 4->Fin 2->F[X])(r: ∀ i j,(w i j).natDegree<=21*c)
    (m:(∑ i, ∑ j,w i j*h^i.val*S.U^j.val*(S.e^128)^(1-j.val))=0):
    ∀ i j,w i j=0:=by
  have n:=wq (wd w S.e p h l) ((wG r o q).trans_lt oT)
    (fun x y=>ud f m x (z _ y))
  rw[wF w f.high f.low] at n
  obtain⟨a,b,c0,d,u,v,g,i⟩ := w5 k _ _ _ _ _ _ _ _ n
  simp only[i,zero_mul,add_zero] at d v g
  simp only[i,d,v,g,zero_mul,add_zero] at b c0 u
  simp only[i,d,v,g,b,c0,u,zero_mul,add_zero] at a
  intro s t
  fin_cases s<;>fin_cases t<;>first | exact a | exact b | exact c0 | exact d | exact u | exact v | exact g | exact i
lemma fPh[PerfectRing F 2]{R:Finset F}(f:Frame S 128 16384 h l p)
    (v:agz S R)(u:h.natDegree=16384)(K:S.U.natDegree<=32768)
    (n:ey9 S.e (S.e*h+p) l):
    896*R.card<=6291456+149*S.U.natDegree:=by
  let c:=S.U.natDegree/128
  by_cases b:R.card<=24*c
  ·unfold c at b;omega
  have top:=f.top
  have D:S.e.natDegree<=c:=by unfold c;omega
  have E:p.natDegree<=c:=by unfold c;omega
  have s:=f.u4e u oQ c oT
  obtain⟨_,_,pu,pv⟩ := f.pack le_rfl
  let B (z:Fin 4×Fin 2×Fin (21*c+1)):F[X]:=
    h^z.1.val*S.U^z.2.1.val*(S.e^128)^(1-z.2.1.val)*X^z.2.2.val
  have I (z):GQ S 3 (1*S.ℓ) (3*c+21*c) (B z):=by
    have G:GQ S 3 0 (3*c) (h^z.1.val):=by
      have q:=(s.1.pow (3-z.1.val)).mul (s.2.pow z.1.val)
      have m:z.1.val<=3:=by omega
      rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
        <- add_mul,Nat.sub_add_cancel m] at q
      exact q
    have H:GQ S 0 (1*S.ℓ) 0 (S.U^z.2.1.val*(S.e^128)^(1-z.2.1.val)):=by
      have q:=(pu.pow z.2.1.val).mul (pv.pow (1-z.2.1.val))
      rw[mul_zero,mul_zero,zero_add, <- add_mul,show z.2.1.val+(1-z.2.1.val)=1 by omega,
        f.len] at q
      rw[f.len];exact q
    simpa only[B,add_zero,zero_add, <- mul_assoc] using ((G.mul H).shift z.2.2.val).raise
      (c':=3*c+21*c) oT
  have k (z):(B z).natDegree<=49152+1*S.U.natDegree+21*c:=by
    have y:(h^z.1.val).natDegree<=49152:=by rw[natDegree_pow,u];omega
    have A:(S.U^z.2.1.val*(S.e^128)^(1-z.2.1.val)).natDegree<=1*S.U.natDegree:=by
      apply natDegree_mul_le.trans
      rw[natDegree_pow,natDegree_pow,natDegree_pow]
      apply(Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 128*S.e.natDegree<=S.U.natDegree by omega)) _).trans
      rw[<- add_mul,show z.2.1.val+(1-z.2.1.val)=1 by omega]
    unfold B
    rw[mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
    exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add y A)) (by rw[natDegree_X_pow];omega))
  have d (w:Fin 4×Fin 2×Fin (21*c+1)->F)(nz:w≠0):
      (∑ z,C (w z)*B z)≠0:=by
    intro m
    let r (i:Fin 4)(j:Fin 2):F[X]:=row (fun t:Fin (21*c+1)=>w (i,j,t))
    have o:(∑ i, ∑ j,r i j*h^i.val*S.U^j.val*(S.e^128)^(1-j.val))=0:=by
      rw[<- m,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl;intro i _
      rw[Fintype.sum_prod_type]
      apply Finset.sum_congr rfl;intro j _
      unfold r row
      rw[Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl;intro t _
      unfold B;ring
    have J:=ub f v c oT D E n r (fun _ _=>arF _) o
    apply nz;funext ⟨i,j,t⟩
    exact row_zero (fun t:Fin (21*c+1)=>w (i,j,t)) (J i j) t
  have g:(3*c+21*c+1)*7 < Fintype.card (Fin 4×Fin 2×Fin (21*c+1)):=by
    simp only[Fintype.card_prod,Fintype.card_fin];omega
  obtain⟨Q,qn,qd,jS⟩ := atq S B 3 (1*S.ℓ) (3*c+21*c) 7 _ I k d
    (by rw[f.len];decide) g
  have a:Pb S ((49152+1*S.U.natDegree+21*c)/7):=⟨7,by decide,Q,qn,by omega,jS⟩
  have x:=aju a v
  unfold c at x;omega
private def wg(w:Fin 3->Fin 4->F[X])(e p h l:F[X]):F[X][X]:=
 ∑ i, ∑ j,step (w i j)*(C e*OX h+C p)^i.val*C e^(2-i.val)*OX l^j.val
private lemma wK{w:Fin 3->Fin 4->F[X]}{e:F[X]}{k d:ℕ}
    (c: ∀ i j,(w i j).natDegree<=k)(a:e.natDegree<=d)(b:p.natDegree<=d):
    (Bivariate.swap (wg w e p h l)).natDegree<=k+2*d:=by
  simp only[wg,map_sum,map_mul,map_add,map_pow,wB,wA,Bivariate.swap_C]
  apply natDegree_sum_le_of_forall_le;intro i _
  apply natDegree_sum_le_of_forall_le;intro j _
  have m:(OX e*C h+OX p).natDegree<=d:=
    (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans
      (by rw[natDegree_C,add_zero];exact(aev e).trans a)) ((aev p).trans b))
  apply natDegree_mul_le.trans
  rw[natDegree_pow,natDegree_C,mul_zero,add_zero]
  apply natDegree_mul_le.trans
  rw[natDegree_pow]
  apply(Nat.add_le_add natDegree_mul_le (Nat.mul_le_mul_left _ ((aev e).trans a))).trans
  rw[natDegree_pow]
  apply(Nat.add_le_add_right (Nat.add_le_add ((bGx _).trans (c i j)) (Nat.mul_le_mul_left _ m)) _).trans
  rw[add_assoc, <- add_mul,show i.val+(2-i.val)=2 by omega]
private lemma wJ{A:Type} [CommRing A](σ:F →+* A)(x y:A)
  (w:Fin 3->Fin 4->F[X])(e p h l:F[X]):
  see σ y x (wg w e p h l)=
  ∑ i, ∑ j,(w i j).eval₂ σ (x+y)*(e.eval₂ σ x*h.eval₂ σ y+p.eval₂ σ x)^i.val *
   (e.eval₂ σ x)^(2-i.val)*(l.eval₂ σ y)^j.val:=by
 simp only[wg,map_sum,map_mul,map_add,map_pow,ajZ,bO4,ats,add_comm]
private lemma w7{w:Fin 3->Fin 4->F[X]}(f:Frame S 256 8192 h l p)
  (g:(∑ i, ∑ j,w i j*h^i.val*S.U^j.val*(S.e^256)^(3-j.val))=0)
  (x:F)(d:S.J.eval x=0/\S.U.eval x=0/\S.e.eval x≠0):
  X^256∣(wg w S.e p h l).map (evalRingHom x):=by
 let I:=Ideal.span ({(X:F[X])^256}:Set F[X])
 let A:=F[X] ⧸ I
 let q:F[X] →+* A:=Ideal.Quotient.mk I
 rw[<- Ideal.mem_span_singleton, <- Ideal.Quotient.eq_zero_iff_mem]
 change q _=0
 rcases subsingleton_or_nontrivial A with G | o
 ·exact Subsingleton.elim _ _
 letI:Nontrivial A:=o
 let σ:F →+* A:=q.comp C
 let y:=q X
 let a:=σ x
 haveI:CharP A 2:=charP_of_injective_ringHom σ.injective 2
 have nil:y^(2^8)=0:=by
  unfold y;rw[<- map_pow]
  exact(Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have b (t:F[X]):t.eval₂ σ a=σ (t.eval x):=eval₂_at_apply _ _
 have r:IsUnit (S.e.eval₂ σ a):=by rw[b];exact(isUnit_iff_ne_zero.mpr d.2.2).map σ
 have n:S.e.eval₂ σ a*h.eval₂ σ a=p.eval₂ σ a:=by
  have z:S.J.eval₂ σ a=0:=by rw[b,d.1,map_zero]
  rw[f.ej,eval₂_add,eval₂_mul,mul_comm] at z
  simpa only[CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
 have m:S.e.eval₂ σ a*h.eval₂ σ y+p.eval₂ σ a=S.e.eval₂ σ a*h.eval₂ σ (a+y):=by
  rw[f.high A σ a y, <- n,mul_add,add_comm]
 have u:S.U.eval₂ σ (a+y)=l.eval₂ σ y*(S.e.eval₂ σ a)^256:=by
  have z:S.U.eval₂ σ a=0:=by rw[b,d.2.1,map_zero]
  rw[f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow] at z
  rw[f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,f.low A σ a y,
   show (256:ℕ)=2^8 by decide,axz σ a y 8 nil,axz σ a y 8 nil]
  linear_combination z
 have c:(q.comp (mapRingHom (evalRingHom x)))=(see σ y a):=by
  ext<;>simp[see,σ,a,y]
 change (q.comp (mapRingHom (evalRingHom x))) (wg w S.e p h l)=0
 rw[c,wJ,m]
 apply(r.pow 768).mul_right_inj.mp
 rw[mul_zero]
 have k:=congrArg (eval₂RingHom σ (a+y)) g
 simp only[map_zero,map_sum,map_mul,map_pow,coe_eval₂RingHom,u,
  show (256:ℕ)=2^8 by decide,axz σ a y 8 nil] at k
 rw[<- mul_zero ((S.e.eval₂ σ a)^2), <- k]
 simp only[Finset.mul_sum]
 apply Finset.sum_congr rfl;intro i _
 apply Finset.sum_congr rfl;intro j _
 rw[mul_pow,mul_pow]
 have D:=show i.val+(2-i.val)=2 by omega
 have E:=show j.val+(3-j.val)=3 by omega
 generalize (S.e.eval₂ σ a)=v
 have s:v^i.val*v^(2-i.val)=v^2:=by rw[<- pow_add,D]
 have B:(v^(2^8))^j.val*(v^(2^8))^(3-j.val)=v^768:=by
  rw[<- pow_add,E, <- pow_mul];rfl
 linear_combination (w i j).eval₂ σ (a+y)*(h.eval₂ σ (a+y))^i.val*(l.eval₂ σ y)^j.val *
  (v^768*s-v^2*B)
def cbj(e r L:F[X]):Prop:=
 ∀ a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃:F[X],
  a₀^256*e^2+b₀^256*r*e+c₀^256*r^2 +
  a₁^256*L*e^2+b₁^256*L*r*e+c₁^256*L*r^2 +
  a₂^256*L^2*e^2+b₂^256*L^2*r*e+c₂^256*L^2*r^2 +
  a₃^256*L^3*e^2+b₃^256*L^3*r*e+c₃^256*L^3*r^2=0 ->
  a₀=0/\b₀=0/\c₀=0/\a₁=0/\b₁=0/\c₁=0 /\
  a₂=0/\b₂=0/\c₂=0/\a₃=0/\b₃=0/\c₃=0
private def wk(e r L a f k b g l c h m d j n:F[X]):F[X][X]:=
 C (e^2)*OX a+C (r*e)*OX f+C (r^2)*OX k +
 C (L*e^2)*OX b+C (L*r*e)*OX g+C (L*r^2)*OX l +
 C (L^2*e^2)*OX c+C (L^2*r*e)*OX h+C (L^2*r^2)*OX m +
 C (L^3*e^2)*OX d+C (L^3*r*e)*OX j+C (L^3*r^2)*OX n
private lemma uh[PerfectRing F 2]{e r L:F[X]}(u:cbj e r L)
    (b g l c h m d j o f k q:F[X])
    (w:(X+C X)^256∣wk e r L b g l c h m d j o f k q):
    b=0/\g=0/\l=0/\c=0/\h=0/\m=0 /\
    d=0/\j=0/\o=0/\f=0/\k=0/\q=0:=by
  have a (t:ℕ):
      residue 256 t b=0/\residue 256 t g=0/\residue 256 t l=0 /\
      residue 256 t c=0/\residue 256 t h=0/\residue 256 t m=0 /\
      residue 256 t d=0/\residue 256 t j=0/\residue 256 t o=0 /\
      residue 256 t f=0/\residue 256 t k=0/\residue 256 t q=0:=by
    have z:=wE t w
    simp only[wk,wy,eval_add,wD] at z
    obtain⟨x0,hx0⟩ := wb t b;obtain⟨y0,hy0⟩ := wb t g;obtain⟨z0,hz0⟩ := wb t l
    obtain⟨x1,hx1⟩ := wb t c;obtain⟨y1,hy1⟩ := wb t h;obtain⟨z1,hz1⟩ := wb t m
    obtain⟨x2,hx2⟩ := wb t d;obtain⟨y2,hy2⟩ := wb t j;obtain⟨z2,hz2⟩ := wb t o
    obtain⟨x3,hx3⟩ := wb t f;obtain⟨y3,hy3⟩ := wb t k;obtain⟨z3,hz3⟩ := wb t q
    rw[hx0,hy0,hz0,hx1,hy1,hz1,hx2,hy2,hz2,hx3,hy3,hz3] at z ⊢
    obtain⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ :=
      u x0 y0 z0 x1 y1 z1 x2 y2 z2 x3 y3 z3 (by
        apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R:=F)))
        linear_combination z)
    simp
  have s (v:F[X])(z: ∀ t,residue 256 t v=0):v=0:=by
    ext n;simpa using congrArg (fun p:F[X]=>p.coeff n) (z (n % 256))
  exact⟨s b (fun t=>(a t).1),s g (fun t=>(a t).2.1),
    s l (fun t=>(a t).2.2.1),s c (fun t=>(a t).2.2.2.1),
    s h (fun t=>(a t).2.2.2.2.1),s m (fun t=>(a t).2.2.2.2.2.1),
    s d (fun t=>(a t).2.2.2.2.2.2.1),s j (fun t=>(a t).2.2.2.2.2.2.2.1),
    s o (fun t=>(a t).2.2.2.2.2.2.2.2.1),s f (fun t=>(a t).2.2.2.2.2.2.2.2.2.1),
    s k (fun t=>(a t).2.2.2.2.2.2.2.2.2.2.1),s q (fun t=>(a t).2.2.2.2.2.2.2.2.2.2.2)⟩
private lemma wP{e:F[X]}(w:Fin 3->Fin 4->F[X])(g:agF h)(j:agF l):
    taylorAlgHom X (wg w e p h l)=
    wk e (e*h+p) l
      (w 0 0+w 1 0*h+w 2 0*h^2 +
       (w 0 1+w 1 1*h+w 2 1*h^2)*l +
       (w 0 2+w 1 2*h+w 2 2*h^2)*l^2 +
       (w 0 3+w 1 3*h+w 2 3*h^2)*l^3)
      (w 1 0+w 1 1*l+w 1 2*l^2+w 1 3*l^3)
      (w 2 0+w 2 1*l+w 2 2*l^2+w 2 3*l^3)
      (w 0 1+w 1 1*h+w 2 1*h^2+(w 0 3+w 1 3*h+w 2 3*h^2)*l^2)
      (w 1 1+w 1 3*l^2)
      (w 2 1+w 2 3*l^2)
      (w 0 2+w 1 2*h+w 2 2*h^2+(w 0 3+w 1 3*h+w 2 3*h^2)*l)
      (w 1 2+w 1 3*l)
      (w 2 2+w 2 3*l)
      (w 0 3+w 1 3*h+w 2 3*h^2)
      (w 1 3)
      (w 2 3):=by
  have c (v:F[X]):taylorAlgHom X (C v)=C v:=taylor_C _ _
  have k (a b:F[X][X]):(a+b)^3=a^3+a^2*b+a*b^2+b^3:=by
    have d:(2:F[X][X])=0:=CharTwo.two_eq_zero
    have f:(3:F[X][X])=1:=by linear_combination d
    calc (a+b)^3=a^3+3*a^2*b+3*a*b^2+b^3:=by ring
      _=a^3+a^2*b+a*b^2+b^3:=by rw[f];ring
  simp only[wg,map_sum,map_mul,map_add,map_pow,c,wH,wl _ g,wl _ j,
    Fin.sum_univ_three,Fin.sum_univ_four,Fin.val_zero,Fin.val_one,Fin.val_two,
    show (3:Fin 4).val=3 by decide,Nat.sub_zero,
    show (2:ℕ)-1=1 by decide,Nat.sub_self,pow_zero,pow_one,mul_one,k]
  simp only[wk,OX,map_add,map_mul,map_pow,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_pow,add_pow_char _ _ 2]
  ring_nf
  simp only[CharTwo.two_eq_zero,mul_zero,add_zero,zero_add]
private lemma w2[PerfectRing F 2]{R:Finset F}(f:Frame S 256 8192 h l p)
    (o:agz S R)(c:ℕ)(EV:24*c < R.card)(g:S.e.natDegree<=c)(k:p.natDegree<=c)
    (a:cbj S.e (S.e*h+p) l)
    (w:Fin 3->Fin 4->F[X])(m: ∀ i j,(w i j).natDegree<=22*c)
    (b:(∑ i, ∑ j,w i j*h^i.val*S.U^j.val*(S.e^256)^(3-j.val))=0):
    ∀ i j,w i j=0:=by
  have d:=wo (wg w S.e p h l) ((wK m g k).trans_lt oT)
    (fun x n=>w7 f b x (o _ n))
  rw[wP w f.high f.low] at d
  obtain⟨a0,b0,c0,a1,b1,c1,a2,b2,c2,a3,b3,c3⟩ :=
    uh a _ _ _ _ _ _ _ _ _ _ _ _ d
  simp only[b3,c3,zero_mul,add_zero] at a3 a2 a1 a0 b2 c2 b1 c1 b0 c0
  simp only[a3,zero_mul,add_zero] at a2 a1 a0
  simp only[b2,c2,zero_mul,add_zero] at a2 a1 a0 b1 c1 b0 c0
  simp only[a2,zero_mul,add_zero] at a1 a0
  simp only[b1,c1,zero_mul,add_zero] at a1 a0 b0 c0
  simp only[a1,b0,c0,zero_mul,add_zero] at a0
  intro s t
  fin_cases s<;>fin_cases t<;>
    first | exact a0 | exact b0 | exact c0 | exact a1 | exact b1 | exact c1 |
            exact a2 | exact b2 | exact c2 | exact a3 | exact b3 | exact c3
lemma ccj[PerfectRing F 2]{R:Finset F}(f:Frame S 256 8192 h l p)
    (v:agz S R)(u:h.natDegree=8192)
    (n:cbj S.e (S.e*h+p) l):
    1408*R.card<=2097152+395*S.U.natDegree:=by
  let c:=S.U.natDegree/256
  by_cases b:R.card<=24*c
  ·unfold c at b;omega
  have top:=f.top
  have D:S.e.natDegree<=c:=by unfold c;omega
  have E:p.natDegree<=c:=by unfold c;omega
  have s:=f.u4e u oQ c oT
  obtain⟨_,_,pu,pv⟩ := f.pack le_rfl
  let B (z:Fin 3×Fin 4×Fin (22*c+1)):F[X]:=
    h^z.1.val*S.U^z.2.1.val*(S.e^256)^(3-z.2.1.val)*X^z.2.2.val
  have I (z):GQ S 2 (3*S.ℓ) (2*c+22*c) (B z):=by
    have G:GQ S 2 0 (2*c) (h^z.1.val):=by
      have q:=(s.1.pow (2-z.1.val)).mul (s.2.pow z.1.val)
      have m:z.1.val<=2:=by omega
      rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
        <- add_mul,Nat.sub_add_cancel m] at q
      exact q
    have H:GQ S 0 (3*S.ℓ) 0 (S.U^z.2.1.val*(S.e^256)^(3-z.2.1.val)):=by
      have q:=(pu.pow z.2.1.val).mul (pv.pow (3-z.2.1.val))
      rw[mul_zero,mul_zero,zero_add, <- add_mul,show z.2.1.val+(3-z.2.1.val)=3 by omega,
        f.len] at q
      rw[f.len];exact q
    simpa only[B,add_zero,zero_add, <- mul_assoc] using ((G.mul H).shift z.2.2.val).raise
      (c':=2*c+22*c) oT
  have k (z):(B z).natDegree<=16384+3*S.U.natDegree+22*c:=by
    have y:(h^z.1.val).natDegree<=16384:=by rw[natDegree_pow,u];omega
    have A:(S.U^z.2.1.val*(S.e^256)^(3-z.2.1.val)).natDegree<=3*S.U.natDegree:=by
      apply natDegree_mul_le.trans
      rw[natDegree_pow,natDegree_pow,natDegree_pow]
      apply(Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree<=S.U.natDegree by omega)) _).trans
      rw[<- add_mul,show z.2.1.val+(3-z.2.1.val)=3 by omega]
    unfold B
    rw[mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
    exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add y A)) (by rw[natDegree_X_pow];omega))
  have d (w:Fin 3×Fin 4×Fin (22*c+1)->F)(nz:w≠0):
      (∑ z,C (w z)*B z)≠0:=by
    intro m
    let r (i:Fin 3)(j:Fin 4):F[X]:=row (fun t:Fin (22*c+1)=>w (i,j,t))
    have o:(∑ i, ∑ j,r i j*h^i.val*S.U^j.val*(S.e^256)^(3-j.val))=0:=by
      rw[<- m,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl;intro i _
      rw[Fintype.sum_prod_type]
      apply Finset.sum_congr rfl;intro j _
      unfold r row
      rw[Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl;intro t _
      unfold B;ring
    have J:=w2 f v c oT D E n r (fun _ _=>arF _) o
    apply nz;funext ⟨i,j,t⟩
    exact row_zero (fun t:Fin (22*c+1)=>w (i,j,t)) (J i j) t
  have g:(2*c+22*c+1)*11 < Fintype.card (Fin 3×Fin 4×Fin (22*c+1)):=by
    simp only[Fintype.card_prod,Fintype.card_fin];omega
  obtain⟨Q,qn,qd,jS⟩ := atq S B 2 (3*S.ℓ) (2*c+22*c) 11 _ I k d
    (by rw[f.len];decide) g
  have a:Pb S ((16384+3*S.U.natDegree+22*c)/11):=⟨11,by decide,Q,qn,by omega,jS⟩
  have x:=aju a v
  unfold c at x;omega
private lemma wX{w:Fin 3->Fin 4->F[X]}(f:Frame S 128 16384 h l p)
  (g:(∑ i, ∑ j,w i j*h^i.val*S.U^j.val*(S.e^128)^(3-j.val))=0)
  (x:F)(d:S.J.eval x=0/\S.U.eval x=0/\S.e.eval x≠0):
  X^128∣(wg w S.e p h l).map (evalRingHom x):=by
 let I:=Ideal.span ({(X:F[X])^128}:Set F[X])
 let A:=F[X] ⧸ I
 let q:F[X] →+* A:=Ideal.Quotient.mk I
 rw[<- Ideal.mem_span_singleton, <- Ideal.Quotient.eq_zero_iff_mem]
 change q _=0
 rcases subsingleton_or_nontrivial A with G | o
 ·exact Subsingleton.elim _ _
 letI:Nontrivial A:=o
 let σ:F →+* A:=q.comp C
 let y:=q X
 let a:=σ x
 haveI:CharP A 2:=charP_of_injective_ringHom σ.injective 2
 have nil:y^(2^7)=0:=by
  unfold y;rw[<- map_pow]
  exact(Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have b (t:F[X]):t.eval₂ σ a=σ (t.eval x):=eval₂_at_apply _ _
 have r:IsUnit (S.e.eval₂ σ a):=by rw[b];exact(isUnit_iff_ne_zero.mpr d.2.2).map σ
 have n:S.e.eval₂ σ a*h.eval₂ σ a=p.eval₂ σ a:=by
  have z:S.J.eval₂ σ a=0:=by rw[b,d.1,map_zero]
  rw[f.ej,eval₂_add,eval₂_mul,mul_comm] at z
  simpa only[CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
 have m:S.e.eval₂ σ a*h.eval₂ σ y+p.eval₂ σ a=S.e.eval₂ σ a*h.eval₂ σ (a+y):=by
  rw[f.high A σ a y, <- n,mul_add,add_comm]
 have u:S.U.eval₂ σ (a+y)=l.eval₂ σ y*(S.e.eval₂ σ a)^128:=by
  have z:S.U.eval₂ σ a=0:=by rw[b,d.2.1,map_zero]
  rw[f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow] at z
  rw[f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,f.low A σ a y,
   show (128:ℕ)=2^7 by decide,axz σ a y 7 nil,axz σ a y 7 nil]
  linear_combination z
 have c:(q.comp (mapRingHom (evalRingHom x)))=(see σ y a):=by
  ext<;>simp[see,σ,a,y]
 change (q.comp (mapRingHom (evalRingHom x))) (wg w S.e p h l)=0
 rw[c,wJ,m]
 apply(r.pow 384).mul_right_inj.mp
 rw[mul_zero]
 have k:=congrArg (eval₂RingHom σ (a+y)) g
 simp only[map_zero,map_sum,map_mul,map_pow,coe_eval₂RingHom,u,
  show (128:ℕ)=2^7 by decide,axz σ a y 7 nil] at k
 rw[<- mul_zero ((S.e.eval₂ σ a)^2), <- k]
 simp only[Finset.mul_sum]
 apply Finset.sum_congr rfl;intro i _
 apply Finset.sum_congr rfl;intro j _
 rw[mul_pow,mul_pow]
 have D:=show i.val+(2-i.val)=2 by omega
 have E:=show j.val+(3-j.val)=3 by omega
 generalize (S.e.eval₂ σ a)=v
 have s:v^i.val*v^(2-i.val)=v^2:=by rw[<- pow_add,D]
 have B:(v^(2^7))^j.val*(v^(2^7))^(3-j.val)=v^384:=by
  rw[<- pow_add,E, <- pow_mul];rfl
 linear_combination (w i j).eval₂ σ (a+y)*(h.eval₂ σ (a+y))^i.val*(l.eval₂ σ y)^j.val *
  (v^384*s-v^2*B)
def dt6(e r L:F[X]):Prop:=
 ∀ a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃:F[X],
  a₀^128*e^2+b₀^128*r*e+c₀^128*r^2 +
  a₁^128*L*e^2+b₁^128*L*r*e+c₁^128*L*r^2 +
  a₂^128*L^2*e^2+b₂^128*L^2*r*e+c₂^128*L^2*r^2 +
  a₃^128*L^3*e^2+b₃^128*L^3*r*e+c₃^128*L^3*r^2=0 ->
  a₀=0/\b₀=0/\c₀=0/\a₁=0/\b₁=0/\c₁=0 /\
  a₂=0/\b₂=0/\c₂=0/\a₃=0/\b₃=0/\c₃=0
private lemma w6[PerfectRing F 2]{e r L:F[X]}(u:dt6 e r L)
    (b g l c h m d j o f k q:F[X])
    (w:(X+C X)^128∣wk e r L b g l c h m d j o f k q):
    b=0/\g=0/\l=0/\c=0/\h=0/\m=0 /\
    d=0/\j=0/\o=0/\f=0/\k=0/\q=0:=by
  have a (t:ℕ):
      residue 128 t b=0/\residue 128 t g=0/\residue 128 t l=0 /\
      residue 128 t c=0/\residue 128 t h=0/\residue 128 t m=0 /\
      residue 128 t d=0/\residue 128 t j=0/\residue 128 t o=0 /\
      residue 128 t f=0/\residue 128 t k=0/\residue 128 t q=0:=by
    have z:=wu t w
    simp only[wk,wp,eval_add,wt] at z
    obtain⟨x0,hx0⟩ := wa t b;obtain⟨y0,hy0⟩ := wa t g;obtain⟨z0,hz0⟩ := wa t l
    obtain⟨x1,hx1⟩ := wa t c;obtain⟨y1,hy1⟩ := wa t h;obtain⟨z1,hz1⟩ := wa t m
    obtain⟨x2,hx2⟩ := wa t d;obtain⟨y2,hy2⟩ := wa t j;obtain⟨z2,hz2⟩ := wa t o
    obtain⟨x3,hx3⟩ := wa t f;obtain⟨y3,hy3⟩ := wa t k;obtain⟨z3,hz3⟩ := wa t q
    rw[hx0,hy0,hz0,hx1,hy1,hz1,hx2,hy2,hz2,hx3,hy3,hz3] at z ⊢
    obtain⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ :=
      u x0 y0 z0 x1 y1 z1 x2 y2 z2 x3 y3 z3 (by
        apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R:=F)))
        linear_combination z)
    simp
  have s (v:F[X])(z: ∀ t,residue 128 t v=0):v=0:=by
    ext n;simpa using congrArg (fun p:F[X]=>p.coeff n) (z (n % 128))
  exact⟨s b (fun t=>(a t).1),s g (fun t=>(a t).2.1),
    s l (fun t=>(a t).2.2.1),s c (fun t=>(a t).2.2.2.1),
    s h (fun t=>(a t).2.2.2.2.1),s m (fun t=>(a t).2.2.2.2.2.1),
    s d (fun t=>(a t).2.2.2.2.2.2.1),s j (fun t=>(a t).2.2.2.2.2.2.2.1),
    s o (fun t=>(a t).2.2.2.2.2.2.2.2.1),s f (fun t=>(a t).2.2.2.2.2.2.2.2.2.1),
    s k (fun t=>(a t).2.2.2.2.2.2.2.2.2.2.1),s q (fun t=>(a t).2.2.2.2.2.2.2.2.2.2.2)⟩
private lemma wW[PerfectRing F 2]{R:Finset F}(f:Frame S 128 16384 h l p)
    (o:agz S R)(c:ℕ)(EV:24*c < R.card)(g:S.e.natDegree<=c)(k:p.natDegree<=c)
    (a:dt6 S.e (S.e*h+p) l)
    (w:Fin 3->Fin 4->F[X])(m: ∀ i j,(w i j).natDegree<=22*c)
    (b:(∑ i, ∑ j,w i j*h^i.val*S.U^j.val*(S.e^128)^(3-j.val))=0):
    ∀ i j,w i j=0:=by
  have d:=wq (wg w S.e p h l) ((wK m g k).trans_lt oT)
    (fun x n=>wX f b x (o _ n))
  rw[wP w f.high f.low] at d
  obtain⟨a0,b0,c0,a1,b1,c1,a2,b2,c2,a3,b3,c3⟩ :=
    w6 a _ _ _ _ _ _ _ _ _ _ _ _ d
  simp only[b3,c3,zero_mul,add_zero] at a3 a2 a1 a0 b2 c2 b1 c1 b0 c0
  simp only[a3,zero_mul,add_zero] at a2 a1 a0
  simp only[b2,c2,zero_mul,add_zero] at a2 a1 a0 b1 c1 b0 c0
  simp only[a2,zero_mul,add_zero] at a1 a0
  simp only[b1,c1,zero_mul,add_zero] at a1 a0 b0 c0
  simp only[a1,b0,c0,zero_mul,add_zero] at a0
  intro s t
  fin_cases s<;>fin_cases t<;>
    first | exact a0 | exact b0 | exact c0 | exact a1 | exact b1 | exact c1 |
            exact a2 | exact b2 | exact c2 | exact a3 | exact b3 | exact c3
lemma bYt[PerfectRing F 2]{R:Finset F}(f:Frame S 128 16384 h l p)
    (v:agz S R)(u:h.natDegree=16384)
    (n:dt6 S.e (S.e*h+p) l):
    704*R.card<=2097152+203*S.U.natDegree:=by
  let c:=S.U.natDegree/128
  by_cases b:R.card<=24*c
  ·unfold c at b;omega
  have top:=f.top
  have D:S.e.natDegree<=c:=by unfold c;omega
  have E:p.natDegree<=c:=by unfold c;omega
  have s:=f.u4e u oQ c oT
  obtain⟨_,_,pu,pv⟩ := f.pack le_rfl
  let B (z:Fin 3×Fin 4×Fin (22*c+1)):F[X]:=
    h^z.1.val*S.U^z.2.1.val*(S.e^128)^(3-z.2.1.val)*X^z.2.2.val
  have I (z):GQ S 2 (3*S.ℓ) (2*c+22*c) (B z):=by
    have G:GQ S 2 0 (2*c) (h^z.1.val):=by
      have q:=(s.1.pow (2-z.1.val)).mul (s.2.pow z.1.val)
      have m:z.1.val<=2:=by omega
      rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
        <- add_mul,Nat.sub_add_cancel m] at q
      exact q
    have H:GQ S 0 (3*S.ℓ) 0 (S.U^z.2.1.val*(S.e^128)^(3-z.2.1.val)):=by
      have q:=(pu.pow z.2.1.val).mul (pv.pow (3-z.2.1.val))
      rw[mul_zero,mul_zero,zero_add, <- add_mul,show z.2.1.val+(3-z.2.1.val)=3 by omega,
        f.len] at q
      rw[f.len];exact q
    simpa only[B,add_zero,zero_add, <- mul_assoc] using ((G.mul H).shift z.2.2.val).raise
      (c':=2*c+22*c) oT
  have k (z):(B z).natDegree<=32768+3*S.U.natDegree+22*c:=by
    have y:(h^z.1.val).natDegree<=32768:=by rw[natDegree_pow,u];omega
    have A:(S.U^z.2.1.val*(S.e^128)^(3-z.2.1.val)).natDegree<=3*S.U.natDegree:=by
      apply natDegree_mul_le.trans
      rw[natDegree_pow,natDegree_pow,natDegree_pow]
      apply(Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 128*S.e.natDegree<=S.U.natDegree by omega)) _).trans
      rw[<- add_mul,show z.2.1.val+(3-z.2.1.val)=3 by omega]
    unfold B
    rw[mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
    exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add y A)) (by rw[natDegree_X_pow];omega))
  have d (w:Fin 3×Fin 4×Fin (22*c+1)->F)(nz:w≠0):
      (∑ z,C (w z)*B z)≠0:=by
    intro m
    let r (i:Fin 3)(j:Fin 4):F[X]:=row (fun t:Fin (22*c+1)=>w (i,j,t))
    have o:(∑ i, ∑ j,r i j*h^i.val*S.U^j.val*(S.e^128)^(3-j.val))=0:=by
      rw[<- m,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl;intro i _
      rw[Fintype.sum_prod_type]
      apply Finset.sum_congr rfl;intro j _
      unfold r row
      rw[Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl;intro t _
      unfold B;ring
    have J:=wW f v c oT D E n r (fun _ _=>arF _) o
    apply nz;funext ⟨i,j,t⟩
    exact row_zero (fun t:Fin (22*c+1)=>w (i,j,t)) (J i j) t
  have g:(2*c+22*c+1)*11 < Fintype.card (Fin 3×Fin 4×Fin (22*c+1)):=by
    simp only[Fintype.card_prod,Fintype.card_fin];omega
  obtain⟨Q,qn,qd,jS⟩ := atq S B 2 (3*S.ℓ) (2*c+22*c) 11 _ I k d
    (by rw[f.len];decide) g
  have a:Pb S ((32768+3*S.U.natDegree+22*c)/11):=⟨11,by decide,Q,qn,by omega,jS⟩
  have x:=aju a v
  unfold c at x;omega
private lemma wj(x:F)(a:F[X])(n:ℕ):
    (a^n).rootMultiplicity x=n*a.rootMultiplicity x:=by
  by_cases b:a=0
  ·subst a
   cases n with
   | zero=>rw[pow_zero,<- C_1,rootMultiplicity_C,zero_mul]
   | succ m=>rw[zero_pow (Nat.succ_ne_zero m),rootMultiplicity_zero,mul_zero]
  induction n with
  | zero=>rw[pow_zero,<- C_1,rootMultiplicity_C,zero_mul]
  | succ n ih=>
    rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n b) b),ih,Nat.succ_mul]
private lemma wI(x:F){a b:F[X]}(d:a≠0)(f:b≠0)
  (k:a.rootMultiplicity x≠b.rootMultiplicity x):
  a+b≠0/\((a+b).rootMultiplicity x=a.rootMultiplicity x \/
  (a+b).rootMultiplicity x=b.rootMultiplicity x):=by
 have c:a+b≠0:=by
  intro z
  have e:=eq_neg_of_add_eq_zero_left z
  rw[CharTwo.neg_eq] at e
  exact k (congrArg (rootMultiplicity x) e)
 have h:=rootMultiplicity_add x c
 have u:a+b+b=a:=by rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have v:a+b+a=b:=by rw[add_comm a b,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have g:=rootMultiplicity_add (p:=a+b) (q:=b) x (by rw[u];exact d)
 have j:=rootMultiplicity_add (p:=a+b) (q:=a) x (by rw[v];exact f)
 rw[u] at g
 rw[v] at j
 exact⟨c,by omega⟩
private lemma wN(x:F){a b:F[X]}{i j:ℕ}(g:i<j)
  (e:(a.rootMultiplicity x)%128<=i\/a=0)
  (f:(b.rootMultiplicity x)%128=j\/b=0):
  ((a+b).rootMultiplicity x)%128<=j\/a+b=0:=by
 by_cases c:a=0
 ·rw[c,zero_add];exact f.imp_left (fun h=>h.le)
 by_cases d:b=0
 ·rw[d,add_zero];exact e.imp_left (fun h=>h.trans g.le)
 have k:=e.resolve_right c
 have l:=f.resolve_right d
 rcases(wI x c d oT).2 with u|u<;>left<;>rw[u]<;>omega
private lemma w3{l:F[X]}(a:agF l)(c:l.coeff 1≠0)(x:F):
  (l-C (l.eval x)).rootMultiplicity x=1:=by
 have e:taylor x l=l+C (l.eval x):=by
  rw[taylor_apply,comp,a F[X] C X (C x),eval₂_C_X]
  congr 1
  exact eval₂_at_apply C x
 have b:l.derivative.eval x≠0:=by
  rw[<- taylor_coeff_one,e,coeff_add,coeff_C,if_neg oQ,add_zero]
  exact c
 have d:¬(l-C (l.eval x)).derivative.IsRoot x:=by
  rw[derivative_sub,derivative_C,sub_zero];exact b
 have n:l-C (l.eval x)≠0:=by
  intro z;apply d;rw[z,derivative_zero];exact eval_zero
 have h:(l-C (l.eval x)).IsRoot x:=by rw[IsRoot,eval_sub,eval_C,sub_self]
 have g:=(rootMultiplicity_pos n).mpr h
 have f:¬1<(l-C (l.eval x)).rootMultiplicity x:=fun r=>d ((one_lt_rootMultiplicity_iff_isRoot n).mp r).2
 omega
private lemma wr[IsAlgClosed F]{l:F[X]}(h:agF l)(p:l.coeff 1≠0)
    (x:F)(a b c:F[X]):
    (a^128+b^128*l+c^128*l^2).rootMultiplicity x%128<=2:=by
  let d:=l-C (l.eval x)
  have o:d.rootMultiplicity x=1:=w3 h p x
  have g:d≠0:=by intro z;rw[z,rootMultiplicity_zero] at o;omega
  obtain⟨u,hu⟩:=IsAlgClosed.exists_pow_nat_eq (l.eval x) (n:=128) oQ
  let v:=a+b*C u+c*C u^2
  have k:a^128+b^128*l+c^128*l^2=v^128+b^128*d+c^128*d^2:=by
    have m:l=d+C (l.eval x):=by unfold d;ring
    have s:(C u:F[X])^128=C (l.eval x):=by rw[<-map_pow,hu]
    have w:v^128=a^128+b^128*C (l.eval x)+c^128*C (l.eval x)^2:=by
      unfold v
      rw[show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2,
         mul_pow,mul_pow,pow_right_comm (C u) 2,show (2:ℕ)^7=128 by decide,s]
    rw[w]
    conv=>lhs;rw[m,add_pow_char _ _ 2]
    ring
  have q:((v^128+b^128*d).rootMultiplicity x)%128<=1\/v^128+b^128*d=0:=by
    apply wN (i:=0) x oQ
    ·left;rw[wj];omega
    by_cases e:b=0
    ·right;rw[e,zero_pow oQ,zero_mul]
    left;rw[rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ e) g),wj,o];omega
  have r:((c^128*d^2).rootMultiplicity x)%128=2\/c^128*d^2=0:=by
    by_cases f:c=0
    ·right;rw[f,zero_pow oQ,zero_mul]
    left;rw[rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ f) (pow_ne_zero _ g)),wj,wj,o];omega
  rw[k]
  rcases wN (i:=1) (j:=2) x oQ q r with t|t
  ·exact t
  rw[t,rootMultiplicity_zero];decide
private lemma w1[IsAlgClosed F]{l e r:F[X]}(n:agF l)
    (o:l.coeff 1≠0)(H:e≠0)(z:r≠0)(x:F)(d0:r.rootMultiplicity x=0)
    (D:3<=e.rootMultiplicity x)(C:e.rootMultiplicity x<125)
    (I:e.rootMultiplicity x≠63)(J:e.rootMultiplicity x≠64)
    (a b c d f g i:F[X])
    (s:a^128*e^2+b^128*r*e+c^128*r^2+d^128*l*e^2+f^128*l*r*e+
      g^128*l^2*e^2+i^128*l^2*r*e=0):c=0:=by
  let A:=(a^128+d^128*l+g^128*l^2)*e^2
  let B:=(b^128+f^128*l+i^128*l^2)*r*e
  have y:A+B=c^128*r^2:=by
    have h:A+B+c^128*r^2=0:=by unfold A B;linear_combination s
    simpa only[CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left h
  by_contra w
  have m:A+B≠0:=by rw[y];exact mul_ne_zero (pow_ne_zero _ w) (pow_ne_zero _ z)
  have k:(A+B).rootMultiplicity x%128=0:=by
    rw[y,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ w) (pow_ne_zero _ z)),
      wj,wj,d0];omega
  have t (an:A≠0):A.rootMultiplicity x%128≠0 /\
      A.rootMultiplicity x=(a^128+d^128*l+g^128*l^2).rootMultiplicity x+2*e.rootMultiplicity x:=by
    have v:=wr n o x a d g
    unfold A at *
    rw[rootMultiplicity_mul an,wj];omega
  have u (bn:B≠0):B.rootMultiplicity x%128≠0 /\
      B.rootMultiplicity x=(b^128+f^128*l+i^128*l^2).rootMultiplicity x+e.rootMultiplicity x:=by
    have v:=wr n o x b f i
    unfold B at *
    rw[rootMultiplicity_mul bn,rootMultiplicity_mul (left_ne_zero_of_mul bn),d0];omega
  by_cases p:A=0
  ·rw[p,zero_add] at k m
   exact(u m).1 k
  by_cases q:B=0
  ·rw[q,add_zero] at k m
   exact(t m).1 k
  obtain⟨na,ha⟩:=t p
  obtain⟨nb,hb⟩:=u q
  have j:A.rootMultiplicity x≠B.rootMultiplicity x:=by
    have E:=wr n o x a d g
    have G:=wr n o x b f i
    clear*-E G ha hb D C
    omega
  rcases(wI x p q j).2 with h|h<;>rw[h] at k
  ·exact na k
  exact nb k
private lemma w8[IsAlgClosed F]{e:F[X]}{k:ℕ}
    (h:77<=e.natDegree)(l:e.natDegree<125)(p:k<=12*(e.natDegree+7)):
    k<128*e.roots.toFinset.card \/ ∃ x,3<=e.rootMultiplicity x/\e.rootMultiplicity x<125 /\
      e.rootMultiplicity x≠63/\e.rootMultiplicity x≠64:=by
  by_cases g:∃ x,3<=e.rootMultiplicity x/\e.rootMultiplicity x<125/\
      e.rootMultiplicity x≠63/\e.rootMultiplicity x≠64
  ·exact .inr g
  left
  let D:=e.roots.toFinset
  have a:(∑ x∈D,e.rootMultiplicity x)=e.natDegree:=ubQ.ujo e D (by unfold D;exact Finset.Subset.refl _)
  have d (x:F):e.rootMultiplicity x<=64/\(e.rootMultiplicity x<=2\/63<=e.rootMultiplicity x):=by
    have b:=ubQ.uj9 e {x}
    rw[Finset.sum_singleton] at b
    have t:=not_exists.mp g x
    omega
  have f:e.natDegree<=2*D.card+62:=by
    by_cases c:∀x∈D,e.rootMultiplicity x<=2
    ·have b:=Finset.sum_le_sum c
     rw[a,Finset.sum_const,smul_eq_mul] at b
     omega
    push Not at c
    obtain⟨x,hx,mx⟩:=c
    have n:=d x
    have r:∀y∈D.erase x,e.rootMultiplicity y<=2:=by
      intro y j
      have m:=(Finset.mem_erase.mp j).1
      have b:=ubQ.uj9 e {y,x}
      rw[Finset.sum_insert (by simpa using m),Finset.sum_singleton] at b
      have o:=d y
      omega
    have b:=Finset.sum_le_sum r
    rw[Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem hx] at b
    have u:=Finset.add_sum_erase D (fun x=>e.rootMultiplicity x) hx
    rw[a] at u
    have:=Finset.card_pos.mpr ⟨x,hx⟩
    omega
  change k<128*D.card
  omega
private lemma ug[IsAlgClosed F] [PerfectRing F 2]
    {e r l:F[X]}(u:e≠0)(S:r≠0)(w:IsCoprime r e)(I:agF l)(P:l.coeff 1≠0)
    (q:77<=e.natDegree)(B:e.natDegree<125)
    (a b c d f g i:F[X])(J:c.natDegree<=12*(e.natDegree+7))
    (E:(X+C X)^128∣wi e r l a b c d f 0 g i 0):c=0:=by
  have k (x:F)(A:0<e.rootMultiplicity x):r.eval x≠0:=by
    have v:e.eval x=0:=(rootMultiplicity_pos u).mp A
    intro D
    obtain⟨s,t,eq⟩:=w
    have h:=congrArg (Polynomial.eval x) eq
    simp[eval_add,eval_mul,D,v] at h
  have m (t:ℕ):residue 128 t c=0:=by
    have z:=wu t E
    simp only[wi,wp,eval_add,wt] at z
    obtain⟨aRoot,hA⟩:=wa t a
    obtain⟨bRoot,hB⟩:=wa t b
    obtain⟨j,hQ⟩:=wa t c
    obtain⟨dRoot,hD⟩:=wa t d
    obtain⟨yRoot,hY⟩:=wa t f
    obtain⟨gRoot,hG⟩:=wa t g
    obtain⟨iRoot,hI⟩:=wa t i
    have T:residue 128 t (0:F[X])=0:=by ext n;simp
    rw[hA,hB,hQ,hD,hY,hG,hI,T] at z
    have o:aRoot^128*e^2+bRoot^128*r*e+j^128*r^2+dRoot^128*l*e^2+yRoot^128*l*r*e+
        gRoot^128*l^2*e^2+iRoot^128*l^2*r*e=0:=by
      apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R:=F)))
      linear_combination z
    suffices j=0 by rw[hQ,this,zero_pow oQ,mul_zero]
    rcases w8 q B J with G|⟨x,M,K,N,O⟩
    ·by_contra H
     have y:(residue 128 t c).natDegree<=c.natDegree:=by
       apply natDegree_le_iff_coeff_eq_zero.mpr
       intro n L
       simp[coeff_residue,coeff_eq_zero_of_natDegree_lt L]
     rw[hQ,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ H),natDegree_pow j] at y
     apply H
     apply bms j e.roots.toFinset oT
     intro x A
     have v:e.eval x=0:=(mem_roots u).mp (Multiset.mem_toFinset.mp A)
     have D:=k x ((rootMultiplicity_pos u).mpr v)
     have h:=congrArg (Polynomial.eval x) o
     simp[eval_add,eval_mul,eval_pow,v,D] at h
     exact h
    have Q:r.rootMultiplicity x=0:=rootMultiplicity_eq_zero (k x oT)
    exact w1 I P u S x Q M K N O aRoot bRoot j dRoot yRoot gRoot iRoot o
  ext n
  simpa using congrArg (fun p:F[X]=>p.coeff n) (m (n%128))
private lemma ui{w:Fin 3->Fin 3->F[X]}(f:Frame S 128 16384 h l p)
  {m q:F[X]}(o:agF m)(r:S.J=m*S.e+q)
  (k:(∑ i, ∑ j,w i j*m^i.val*S.U^j.val*(S.e^128)^(2-j.val))=0)
  (x:F)(g:S.J.eval x=0/\S.U.eval x=0/\S.e.eval x≠0):
  X^128∣(wc w S.e q m l).map (evalRingHom x):=by
 let I:=Ideal.span ({(X:F[X])^128}:Set F[X])
 let A:=F[X] ⧸ I
 let b:F[X] →+* A:=Ideal.Quotient.mk I
 rw[<- Ideal.mem_span_singleton, <- Ideal.Quotient.eq_zero_iff_mem]
 change b _=0
 rcases subsingleton_or_nontrivial A with M | D
 ·exact Subsingleton.elim _ _
 letI:Nontrivial A:=D
 let σ:F →+* A:=b.comp C
 let y:=b X
 let a:=σ x
 haveI:CharP A 2:=charP_of_injective_ringHom σ.injective 2
 have nil:y^(2^7)=0:=by
  unfold y;rw[<- map_pow]
  exact(Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have c (t:F[X]):t.eval₂ σ a=σ (t.eval x):=eval₂_at_apply _ _
 have E:IsUnit (S.e.eval₂ σ a):=by rw[c];exact(isUnit_iff_ne_zero.mpr g.2.2).map σ
 have B:S.e.eval₂ σ a*m.eval₂ σ a=q.eval₂ σ a:=by
  have z:S.J.eval₂ σ a=0:=by rw[c,g.1,map_zero]
  rw[r,eval₂_add,eval₂_mul,mul_comm] at z
  simpa only[CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
 have s:S.e.eval₂ σ a*m.eval₂ σ y+q.eval₂ σ a=S.e.eval₂ σ a*m.eval₂ σ (a+y):=by
  rw[o A σ a y, <- B,mul_add,add_comm]
 have u:S.U.eval₂ σ (a+y)=l.eval₂ σ y*(S.e.eval₂ σ a)^128:=by
  have z:S.U.eval₂ σ a=0:=by rw[c,g.2.1,map_zero]
  rw[f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow] at z
  rw[f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,f.low A σ a y,
   show (128:ℕ)=2^7 by decide,axz σ a y 7 nil,axz σ a y 7 nil]
  linear_combination z
 have d:(b.comp (mapRingHom (evalRingHom x)))=(see σ y a):=by
  ext<;>simp[see,σ,a,y]
 change (b.comp (mapRingHom (evalRingHom x))) (wc w S.e q m l)=0
 rw[d,wC,s]
 apply(E.pow 256).mul_right_inj.mp
 rw[mul_zero]
 have n:=congrArg (eval₂RingHom σ (a+y)) k
 simp only[map_zero,map_sum,map_mul,map_pow,coe_eval₂RingHom,u,
  show (128:ℕ)=2^7 by decide,axz σ a y 7 nil] at n
 rw[<- mul_zero ((S.e.eval₂ σ a)^2), <- n]
 simp only[Finset.mul_sum]
 apply Finset.sum_congr rfl;intro i _
 apply Finset.sum_congr rfl;intro j _
 rw[mul_pow,mul_pow]
 have K:=show i.val+(2-i.val)=2 by omega
 have L:=show j.val+(2-j.val)=2 by omega
 generalize (S.e.eval₂ σ a)=v
 have G:v^i.val*v^(2-i.val)=v^2:=by rw[<- pow_add,K]
 have H:(v^(2^7))^j.val*(v^(2^7))^(2-j.val)=v^256:=by
  rw[<- pow_add,L, <- pow_mul];rfl
 linear_combination (w i j).eval₂ σ (a+y)*(m.eval₂ σ (a+y))^i.val*(l.eval₂ σ y)^j.val *
  (v^256*G-v^2*H)
private lemma uf{w:Fin 3->Fin 3->F[X]}(f:Frame S 128 16384 h l p)
    {m:F[X]}(E:m.natDegree=16384){k:ℕ}(u:∀ i j,(w i j).natDegree<=k)
    (M:k<16384)(N:16384+k<S.U.natDegree)
    (r:(∑ i, ∑ j,w i j*m^i.val*S.U^j.val*(S.e^128)^(2-j.val))=0)
    (A:w 2 0=0)(B:w 2 1=0)(C:w 2 2=0): ∀ i j,w i j=0:=by
  have q:=f.redU
  rw[f.len] at q
  have o (j:Fin 3)(dv:S.U∣w 0 j+w 1 j*m):w 0 j=0/\w 1 j=0:=by
    have K:=u 0 j
    have L:=u 1 j
    have s:w 0 j+w 1 j*m=0:=by
      by_contra I
      have O:=(natDegree_le_of_dvd dv I).trans (natDegree_add_le _ _)
      have P:(w 1 j*m).natDegree<=k+16384:=natDegree_mul_le.trans oT
      omega
    have D:w 1 j=0:=by
      by_contra G
      have H:m≠0:=by intro z;rw[z,natDegree_zero] at E;omega
      have d:=natDegree_mul G H
      rw[eq_neg_of_add_eq_zero_right s,natDegree_neg] at d
      omega
    exact⟨by simpa only[D,zero_mul,add_zero] using s,D⟩
  have v:(w 0 0+w 1 0*m)*(S.e^128)^2 +
      ((w 0 1+w 1 1*m)*S.e^128+(w 0 2+w 1 2*m)*S.U)*S.U=0:=by
    simp only[Fin.sum_univ_three,Fin.val_zero,Fin.val_one,Fin.val_two,Nat.sub_zero,
      show (2:ℕ)-1=1 by decide,Nat.sub_self,pow_zero,pow_one,mul_one,
      A,B,C,zero_mul,add_zero] at r
    linear_combination r
  obtain⟨a,b⟩ := o 0 ((q.pow_right (n:=2)).dvd_of_dvd_mul_right
    (by rw[eq_neg_of_add_eq_zero_left v];exact dvd_neg.mpr (dvd_mul_left _ _)))
  rw[a,b,zero_mul,add_zero,zero_mul,zero_add] at v
  have t:=(mul_eq_zero.mp v).resolve_right f.un
  obtain⟨c,d⟩ := o 1 (q.dvd_of_dvd_mul_right
    (by rw[eq_neg_of_add_eq_zero_left t];exact dvd_neg.mpr (dvd_mul_left _ _)))
  rw[c,d,zero_mul,add_zero,zero_mul,zero_add] at t
  have J:=(mul_eq_zero.mp t).resolve_right f.un
  obtain⟨g,i⟩ := o 2 (by rw[J];exact dvd_zero _)
  intro x y
  fin_cases x<;>fin_cases y<;>first
    | exact a | exact b | exact c | exact d | exact g | exact i | exact A | exact B | exact C
private lemma w9[IsAlgClosed F] [PerfectRing F 2]{R:Finset F}
    (f:Frame S 128 16384 h l p)(z:agz S R)
    {m q:F[X]}(g:agF m)(k:S.J=m*S.e+q)(y:l.coeff 1≠0)
    (r:m.natDegree=16384)(s:q.natDegree<=S.e.natDegree+7)
    (a:77<=S.e.natDegree)(v:S.e.natDegree<118)
    (dy:S.U.natDegree=128*S.e.natDegree+8192)
    (EV:14*(S.e.natDegree+7)<R.card)
    (w:Fin 3->Fin 3->F[X])(d:∀ i j,(w i j).natDegree<=12*(S.e.natDegree+7))
    (n:w 2 1=0)(o:w 2 2=0)
    (b:(∑ i,∑ j,w i j*m^i.val*S.U^j.val*(S.e^128)^(2-j.val))=0):
    ∀ i j,w i j=0:=by
  have c:=wq (wc w S.e q m l) ((wv d oT s).trans_lt oT)
    (fun x u=>ui f g k b x (z x u))
  rw[ww w g f.low,n,o] at c
  simp only[zero_mul,add_zero] at c
  have t:S.e*m+q=S.J:=by rw[mul_comm,<-k]
  rw[t] at c
  have A:=ug f.en f.jn f.red f.low y a oT _ _ _ _ _ _ _ (d 2 0) c
  exact uf f r d oT oT b A n o
private def wh:Fin 7->Fin 3×Fin 3:=
 ![(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0)]
private lemma w4(u:Fin 7->F[X]):
  (∑ i,u i)=u 0+u 1+u 2+(u 3+u 4+u 5)+u 6:=by
 simp[Fin.sum_univ_succ,add_assoc]
lemma iOW[IsAlgClosed F] [PerfectRing F 2]{R:Finset F}
    (f:Frame S 128 16384 h l p)(O:agz S R)
    {m q:F[X]}(P:agF m)(W:S.J=m*S.e+q)(nz:l.coeff 1≠0)
    (L:m.natDegree=16384)(T:q.natDegree<=S.e.natDegree+7)
    (y:77<=S.e.natDegree)(G:S.e.natDegree<118)
    (dy:S.U.natDegree=128*S.e.natDegree+8192)
    (K:GQ S 1 0 (S.e.natDegree+7) 1/\GQ S 1 0 (S.e.natDegree+7) m):
    192*R.card<=502400+67*S.U.natDegree:=by
  let c:=S.e.natDegree+7
  by_cases g:R.card<=14*c
  ·unfold c at g;omega
  have A:14*(S.e.natDegree+7)<R.card:=lt_of_not_ge g
  obtain⟨_,_,pu,pv⟩:=f.pack le_rfl
  let b (i j:Fin 3):=m^i.val*S.U^j.val*(S.e^128)^(2-j.val)
  let B (z:Fin 7×Fin (12*c+1)):=b (wh z.1).1 (wh z.1).2*X^z.2.val
  have pk (z:Fin 7×Fin (12*c+1)):GQ S 2 (2*S.ℓ) (2*c+12*c) (B z):=by
    let i:=(wh z.1).1
    let j:=(wh z.1).2
    have p1:GQ S 2 0 (2*c) (m^i.val):=by
      have t:=(K.1.pow (2-i.val)).mul (K.2.pow i.val)
      rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,<- add_mul,
        Nat.sub_add_cancel (show i.val<=2 by omega)] at t
      exact t
    have p2:GQ S 0 (2*S.ℓ) 0 (S.U^j.val*(S.e^128)^(2-j.val)):=by
      have t:=(pu.pow j.val).mul (pv.pow (2-j.val))
      rw[mul_zero,mul_zero,zero_add,<- add_mul,show j.val+(2-j.val)=2 by omega,f.len] at t
      rw[f.len];exact t
    simpa only[B,b,i,j,add_zero,zero_add,<-mul_assoc] using
      ((p1.mul p2).shift z.2.val).raise (c':=2*c+12*c) oT
  have E (z:Fin 7×Fin (12*c+1)):(B z).natDegree<=16384+2*S.U.natDegree+12*c:=by
    have d (i j:Fin 3)(k:2*i.val+j.val<=4):
        (b i j).natDegree<=16384+2*S.U.natDegree:=by
      refine natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans ?_)
      rw[natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,L,dy,
        Nat.mul_add j.val]
      have hh:2-j.val+j.val=2:=by omega
      have t:=congrArg (fun a:ℕ=>a*(128*S.e.natDegree)) hh
      rw[add_mul] at t
      omega
    have k:∀n:Fin 7,2*(wh n).1.val+(wh n).2.val<=4:=by decide
    exact natDegree_mul_le.trans (Nat.add_le_add (d _ _ (k z.1))
       (by rw[natDegree_X_pow];omega))
  have x (w:Fin 7×Fin (12*c+1)->F)(wn:w≠0):
      (∑ z,C (w z)*B z)≠0:=by
    intro H
    let a (i:Fin 7):=row (fun t:Fin (12*c+1)=>w (i,t))
    let r:Fin 3->Fin 3->F[X]:=![![a 0,a 1,a 2],![a 3,a 4,a 5],![a 6,0,0]]
    have V:∀i j,(r i j).natDegree<=12*c:=by
      intro i j
      have s (n:Fin 7):(a n).natDegree<=12*c:=arF _
      have M:(0:F[X]).natDegree<=12*c:=by rw[natDegree_zero];omega
      fin_cases i<;>fin_cases j
      ·exact s 0
      ·exact s 1
      ·exact s 2
      ·exact s 3
      ·exact s 4
      ·exact s 5
      ·exact s 6
      ·exact M
      ·exact M
    have u:(∑ n,a n*b (wh n).1 (wh n).2)=0:=by
      rw[<-H,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro n _
      unfold a row
      rw[Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      unfold B
      ring
    have I:(∑ i,∑ j,r i j*m^i.val*S.U^j.val*(S.e^128)^(2-j.val))=0:=by
      rw[w4] at u
      simp only[Fin.sum_univ_three,mul_assoc]
      simp only[b,mul_assoc] at u
      rw[show r 2 1=0 from rfl,show r 2 2=0 from rfl]
      simp only[zero_mul,add_zero]
      exact u
    have v:=w9 f O P W nz L T y G dy A r V rfl rfl I
    apply wn
    funext ⟨n,t⟩
    apply row_zero (fun q:Fin (12*c+1)=>w (n,q)) _ t
    fin_cases n
    ·exact v 0 0
    ·exact v 0 1
    ·exact v 0 2
    ·exact v 1 0
    ·exact v 1 1
    ·exact v 1 2
    ·exact v 2 0
  have D:(2*c+12*c+1)*6<Fintype.card (Fin 7×Fin (12*c+1)):=by
    simp only[Fintype.card_prod,Fintype.card_fin];omega
  obtain⟨Q,qn,qd,k⟩:=atq S B 2 (2*S.ℓ) (2*c+12*c) 6 _ pk E x
    (by rw[f.len];decide) D
  have o:Pb S ((16384+2*S.U.natDegree+12*c)/6):=⟨6,by decide,Q,qn,by omega,k⟩
  have N:=aju o O
  clear*-N dy c
  unfold c at N
  omega
