import ProximityPrize.SubmissionBinaryLower.NarrowPrefix67
import ProximityPrize.SubmissionBinaryLower.Joint32Lift71
import ProximityPrize.SubmissionBinaryLower.LevelBalance71
import ProximityPrize.SubmissionBinaryLower.HighLayer71
import ProximityPrize.SubmissionBinaryLower.CubeLayer71
import ProximityPrize.SubmissionBinaryLower.MassCancelG69
import ProximityPrize.SubmissionBinaryLower.GridPlusG69
import ProximityPrize.SubmissionBinaryLower.AffineRank71
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5400
namespace ProximityPrize.SubmissionBinaryLower.ucG.uvA
open Polynomial ucw uoI ujy
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
local notation (priority := high) "X" => Polynomial.X
private theorem K2 (e:ℕ) [PerfectRing F 2] (i:ℕ) (p:F[X]):
    ∃ q:F[X],residue (2 ^ e) i p=Polynomial.X ^ i*q ^ (2 ^ e):=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>
    obtain ⟨a,ea⟩:=hp;obtain ⟨b,eb⟩:=hq
    exact ⟨a+b,by rw [BGy,ea,eb,add_pow_char_pow _ _ 2,mul_add]⟩
  | monomial n c=>
    have hq0:(2 ^ e:ℕ) ≠ 0:=pow_ne_zero e (by decide)
    by_cases eq:n % 2 ^ e=i
    . have h:residue (2 ^ e) i (monomial n c)=monomial n c:=by
        ext j;by_cases k:n=j
        . subst j;simp [AVl,eq]
        . simp [AVl,coeff_monomial,k]
      let z:=((frobeniusEquiv F 2).symm^[e]) c
      have d:z ^ (2 ^ e)=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c e
      refine ⟨C z*Polynomial.X ^ (n/2 ^ e),?_⟩
      have hdiv:i+n/2 ^ e*2 ^ e=n:=by
        have:=Nat.div_add_mod n (2 ^ e);rw [Nat.mul_comm,eq] at this;omega
      rw [h, <-C_mul_X_pow_eq_monomial,mul_pow, <-map_pow,d, <-pow_mul,mul_left_comm, <-pow_add,hdiv]
    . refine ⟨0,?_⟩
      rw [zero_pow hq0,mul_zero]
      ext j;by_cases k:n=j
      . subst j;simp [AVl,eq]
      . simp [AVl,coeff_monomial,k]
private def K4 (q i:ℕ) (p:F[X][X]):F[X][X]:=
  AddMonoidAlgebra.ofCoeff (p.coeff.filter (fun n=>n % q=i))
private theorem K8 (q i:ℕ) (p:F[X][X]) (n:ℕ):
    (K4 q i p).coeff n=if n % q=i then p.coeff n else 0:=by
  rw [K4,AddMonoidAlgebra.coeff_ofCoeff,Finsupp.filter_apply]
private theorem K9 (q i:ℕ) (p r:F[X][X]):
    K4 q i (p+r)=K4 q i p+K4 q i r:=by
  ext n;simp only [K8,coeff_add];split_ifs<;>simp
private theorem LR (q i:ℕ) (a:F[X]) (p:F[X][X]):
    K4 q i (C a*p)=C a*K4 q i p:=by
  ext n;simp only [K8,coeff_C_mul];split_ifs<;>simp
private theorem Lx (q i:ℕ) (p:F[X][X]):
    K4 q i (X ^ q*p)=X ^ q*K4 q i p:=by
  ext n;simp only [K8,coeff_X_pow_mul']
  by_cases hle:q<=n
  . have Axs:(n -q) % q=n % q:=by
      rw [<-Nat.add_mod_right (n -q) q,Nat.sub_add_cancel hle]
    by_cases hi:n % q=i<;>simp [hle,hi,Axs]
  . simp [hle]
private theorem L9 (e i:ℕ) {p:F[X][X]} (dv:(X+C X) ^ (2 ^ e)∣p):
    (K4 (2 ^ e) i p).eval X=0:=by
  obtain ⟨v,rfl⟩:=dv
  rw [add_pow_char_pow _ _ 2,add_mul, <-map_pow,K9,Lx,LR]
  simp [CharTwo.add_self_eq_zero]
private theorem L8 (q i:ℕ) (p a:F[X]):
    (K4 q i (C a*AFa p)).eval X=a*residue q i p:=by
  have eq:K4 q i (AFa p)=AFa (residue q i p):=by
    ext n;simp only [K8,AFa,coeff_map,AVl];split_ifs<;>simp
  rw [LR,eq,eval_mul,eval_C,AFa,eval_map,eval₂_C_X]
private theorem FF7 (p:F[X]):Bivariate.swap (AFa p)=C p:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>simp only [AFa,Polynomial.map_add,map_add] at*;rw [hp,hq]
  | monomial j x=>
    rw [<-C_mul_X_pow_eq_monomial]
    simp only [AFa,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
      map_mul,map_pow,Bivariate.swap_C_C,Bivariate.swap_Y]
private theorem FF8 (p:F[X]):Bivariate.swap (step p)=step p:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>simp only [step,AFa,Polynomial.map_add,add_comp,map_add] at*;rw [hp,hq]
  | monomial j x=>
    rw [<-C_mul_X_pow_eq_monomial]
    simp only [step,AFa,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
      mul_comp,C_comp,pow_comp,X_comp,map_mul,map_pow,map_add,Bivariate.swap_C_C,
      Bivariate.swap_Y,Bivariate.swap_C,add_comm]
private theorem EWT (p:F[X][X]) (i j:ℕ):
    ((Bivariate.swap p).coeff i).coeff j=(p.coeff j).coeff i:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>simp only [map_add,coeff_add,hp,hq]
  | monomial n p=>
    induction p using Polynomial.induction_on' with
    | add p q hp hq=>simp only [map_add,coeff_add,hp,hq]
    | monomial m c=>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hi:m=i<;>by_cases hj:n=j<;>simp [coeff_monomial,Finsupp.single_apply, *]
private theorem L5 (q:ℕ) {R:Finset F} (P:F[X][X])
    (small:(Bivariate.swap P).natDegree<R.card)
    (zero:∀ x∈R,X ^ q∣P.map (evalRingHom x)):
    (X+C X) ^ q∣taylorAlgHom X P:=by
  have u:X ^ q∣P:=by
    apply X_pow_dvd_iff.mpr;intro j hj
    apply Dzu _ R
    . apply lt_of_le_of_lt _ small
      apply natDegree_le_iff_coeff_eq_zero.mpr;intro i hi
      rw [<-EWT,coeff_eq_zero_of_natDegree_lt hi,coeff_zero]
    . intro x hx
      have h:=X_pow_dvd_iff.mp (zero x hx) j hj
      simpa using h
  simpa using _root_.map_dvd (taylorAlgHom X) u
variable {S:Source F} {p h l:F[X]}
private def K3 (a b:ℕ) (w:Fin (a+1) ->Fin (b+1) ->F[X]) (e p h l:F[X]):F[X][X]:=
  ∑ i,∑ j,step (w i j)*(C e*AFa h+C p) ^ i.val*C e ^ (a -i.val)*AFa l ^ j.val
private theorem L7 {a b:ℕ} {w:Fin (a+1) ->Fin (b+1) ->F[X]} {e:F[X]} {k d:ℕ}
    (dw:∀ i j,(w i j).natDegree<=k) (de:e.natDegree<=d) (dp:p.natDegree<=d):
    (Bivariate.swap (K3 a b w e p h l)).natDegree<=k+a*d:=by
  simp only [K3,map_sum,map_mul,map_add,map_pow,FF8,FF7,Bivariate.swap_C]
  apply natDegree_sum_le_of_forall_le;intro i _
  apply natDegree_sum_le_of_forall_le;intro j _
  have m:(AFa e*C h+AFa p).natDegree<=d:=
    (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans
      (by rw [natDegree_C,add_zero];exact (AiC e).trans de)) ((AiC p).trans dp))
  apply natDegree_mul_le.trans
  rw [natDegree_pow,natDegree_C,mul_zero,add_zero]
  apply natDegree_mul_le.trans
  rw [natDegree_pow]
  apply (Nat.add_le_add natDegree_mul_le (Nat.mul_le_mul_left _ ((AiC e).trans de))).trans
  rw [natDegree_pow]
  apply (Nat.add_le_add_right (Nat.add_le_add ((EqY _).trans (dw i j)) (Nat.mul_le_mul_left _ m)) _).trans
  rw [add_assoc, <-add_mul,show i.val+(a -i.val)=a by have:=i.isLt;omega]
private theorem Ln {A:Type} [CommRing A] (σ:F→+*A) (x y:A) (a b:ℕ)
    (w:Fin (a+1) ->Fin (b+1) ->F[X]) (e p h l:F[X]):
    see σ y x (K3 a b w e p h l)=
    ∑ i,∑ j,(w i j).eval₂ σ (x+y)*(e.eval₂ σ x*h.eval₂ σ y+p.eval₂ σ x) ^ i.val*
      (e.eval₂ σ x) ^ (a -i.val)*(l.eval₂ σ y) ^ j.val:=by
  simp only [K3,map_sum,map_mul,map_add,map_pow,A5b,FmC,BYq,add_comm]
private theorem L6 (e D a b:ℕ) {w:Fin (a+1) ->Fin (b+1) ->F[X]}
    (f:Frame S (2 ^ e) D h l p)
    (rel:(∑ i,∑ j,w i j*h ^ i.val*S.U ^ j.val*(S.e ^ (2 ^ e)) ^ (b -j.val))=0)
    (x:F) (hx:S.J.eval x=0/\ S.U.eval x=0/\ S.e.eval x ≠ 0):
    X ^ (2 ^ e)∣(K3 a b w S.e p h l).map (evalRingHom x):=by
  let I:=Ideal.span ({(X:F[X]) ^ (2 ^ e)}:Set F[X])
  let A:=F[X] ⧸ I
  let q:F[X]→+*A:=Ideal.Quotient.mk I
  rw [<-Ideal.mem_span_singleton, <-Ideal.Quotient.eq_zero_iff_mem]
  change q _=0
  rcases subsingleton_or_nontrivial A with hs | ht
  . exact Subsingleton.elim _ _
  letI:Nontrivial A:=ht
  let σ:F→+*A:=q.comp C
  let y:=q X
  let α:=σ x
  haveI:CharP A 2:=charP_of_injective_ringHom σ.injective 2
  have nil:y ^ (2 ^ e)=0:=by
    unfold y;rw [<-map_pow]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
  have ev (t:F[X]):t.eval₂ σ α=σ (t.eval x):=eval₂_at_apply _ _
  have hu:IsUnit (S.e.eval₂ σ α):=by rw [ev];exact (isUnit_iff_ne_zero.mpr hx.2.2).map σ
  have hj:S.e.eval₂ σ α*h.eval₂ σ α=p.eval₂ σ α:=by
    have z:S.J.eval₂ σ α=0:=by rw [ev,hx.1,map_zero]
    rw [f.ej,eval₂_add,eval₂_mul,mul_comm] at z
    simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
  have hh:S.e.eval₂ σ α*h.eval₂ σ y+p.eval₂ σ α=S.e.eval₂ σ α*h.eval₂ σ (α+y):=by
    rw [f.high A σ α y, <-hj,mul_add,add_comm]
  have u:S.U.eval₂ σ (α+y)=l.eval₂ σ y*(S.e.eval₂ σ α) ^ (2 ^ e):=by
    have z:S.U.eval₂ σ α=0:=by rw [ev,hx.2.1,map_zero]
    rw [f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow] at z
    rw [f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,f.low A σ α y,
      CxH σ α y e nil,CxH σ α y e nil]
    linear_combination z
  have evQ:(q.comp (mapRingHom (evalRingHom x)))=(see σ y α):=by
    ext<;>simp [see,σ,α,y]
  change (q.comp (mapRingHom (evalRingHom x))) (K3 a b w S.e p h l)=0
  rw [evQ,Ln,hh]
  apply (hu.pow (2 ^ e*b)).mul_right_inj.mp
  rw [mul_zero]
  have vv:=congrArg (eval₂RingHom σ (α+y)) rel
  simp only [map_zero,map_sum,map_mul,map_pow,coe_eval₂RingHom,u,CxH σ α y e nil] at vv
  rw [<-mul_zero ((S.e.eval₂ σ α) ^ a), <-vv]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  rw [mul_pow,mul_pow]
  have ri:i.val+(a -i.val)=a:=by have:=i.isLt;omega
  have rj:j.val+(b -j.val)=b:=by have:=j.isLt;omega
  generalize (S.e.eval₂ σ α)=v
  have i2:v ^ i.val*v ^ (a -i.val)=v ^ a:=by rw [<-pow_add,ri]
  have j2:(v ^ (2 ^ e)) ^ j.val*(v ^ (2 ^ e)) ^ (b -j.val)=v ^ (2 ^ e*b):=by
    rw [<-pow_add,rj, <-pow_mul]
  linear_combination (w i j).eval₂ σ (α+y)*(h.eval₂ σ (α+y)) ^ i.val*(l.eval₂ σ y) ^ j.val*
    (v ^ (2 ^ e*b)*i2 -v ^ a*j2)
private theorem DUY (p:F[X]):taylorAlgHom X (step p)=AFa p:=by
  change taylor X (taylor X (AFa p))=_
  rw [taylor_taylor,CharTwo.add_self_eq_zero,taylor_zero]
private theorem Bjy (p:F[X]) (add:BBq p):
    taylorAlgHom X (AFa p)=C p+AFa p:=by
  have a:=add (F[X][X]) (C.comp C) (C X) X
  have b:eval₂RingHom ((C:F[X]→+*F[X][X]).comp C) (C X)=
    C.comp (RingHom.id F[X]):=by ext<;>simp
  have c:eval₂RingHom ((C:F[X]→+*F[X][X]).comp C) X=mapRingHom C:=by ext<;>simp
  have d:eval₂RingHom ((C:F[X]→+*F[X][X]).comp C) (C X+X)=
    (taylorAlgHom X).toRingHom.comp (mapRingHom C):=by
    have et (v:F[X][X]):(taylorAlgHom X) v=taylor X v:=rfl
    ext<;>simp [et,taylor_apply,add_comm]
  exact (DFunLike.congr_fun d p).symm.trans (a.trans
    (congrArg₂ (·+·) (DFunLike.congr_fun b p) (DFunLike.congr_fun c p)))
private theorem K5 (e D a b c k mult:ℕ) {R:Finset F}
    (f:Frame S (2 ^ e) D h l p) (rt:A0L S R)
    (dh:h.natDegree=D) (hD:0<D) (de:S.e.natDegree<=c) (dp:p.natDegree<=c)
    (hm:0<mult) (hml:mult<=2 ^ e)
    (Bdr:(a*c+k+1)*mult<(a+1)*((b+1)*(k+1)))
    (EHw:∀ w:Fin (a+1) ->Fin (b+1) ->F[X],
      (∀ i j,(w i j).natDegree<=k) ->
      (∑ i,∑ j,w i j*h ^ i.val*S.U ^ j.val*(S.e ^ (2 ^ e)) ^ (b -j.val))=0 ->
      ∀ i j,w i j=0):
    mult*R.card<=a*D+b*S.U.natDegree+k:=by
  have top:=f.top
  have ax:=f.u4e dh hD c (max_le de dp)
  obtain ⟨_,_,pu,pv⟩:=f.pack le_rfl
  let B (z:Fin (a+1) × Fin (b+1) × Fin (k+1)):F[X]:=
    h ^ z.1.val*S.U ^ z.2.1.val*(S.e ^ (2 ^ e)) ^ (b -z.2.1.val)*X ^ z.2.2.val
  have pk (z):ABj S a (b*S.ℓ) (a*c+k) (B z):=by
    have p1:ABj S a 0 (a*c) (h ^ z.1.val):=by
      have q:=(ax.1.pow (a -z.1.val)).mul (ax.2.pow z.1.val)
      have hz:z.1.val<=a:=Nat.lt_succ_iff.mp z.1.isLt
      rw [one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
        <-add_mul,Nat.sub_add_cancel hz] at q
      exact q
    have p2:ABj S 0 (b*S.ℓ) 0 (S.U ^ z.2.1.val*(S.e ^ (2 ^ e)) ^ (b -z.2.1.val)):=by
      have q:=(pu.pow z.2.1.val).mul (pv.pow (b -z.2.1.val))
      have hz:z.2.1.val<=b:=Nat.lt_succ_iff.mp z.2.1.isLt
      rw [mul_zero,mul_zero,zero_add, <-add_mul,Nat.add_sub_of_le hz,f.len] at q
      rw [f.len];exact q
    simpa only [B,add_zero,zero_add, <-mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
      (c':=a*c+k) (by have:=z.2.2.isLt;omega)
  have deg (z):(B z).natDegree<=a*D+b*S.U.natDegree+k:=by
    have d1:(h ^ z.1.val).natDegree<=a*D:=by
      rw [natDegree_pow,dh];exact Nat.mul_le_mul_right D (Nat.lt_succ_iff.mp z.1.isLt)
    have d2:(S.U ^ z.2.1.val*(S.e ^ (2 ^ e)) ^ (b -z.2.1.val)).natDegree<=b*S.U.natDegree:=by
      apply natDegree_mul_le.trans
      rw [natDegree_pow,natDegree_pow,natDegree_pow]
      have hse:2 ^ e*S.e.natDegree<=S.U.natDegree:=by omega
      have h1:(b -z.2.1.val)*(2 ^ e*S.e.natDegree)<=(b -z.2.1.val)*S.U.natDegree:=
        Nat.mul_le_mul_left _ hse
      have h2:z.2.1.val+(b -z.2.1.val)=b:=Nat.add_sub_of_le (Nat.lt_succ_iff.mp z.2.1.isLt)
      calc z.2.1.val*S.U.natDegree+(b -z.2.1.val)*(2 ^ e*S.e.natDegree)
          <=z.2.1.val*S.U.natDegree+(b -z.2.1.val)*S.U.natDegree:=Nat.add_le_add_left h1 _
        _=b*S.U.natDegree:=by rw [<-add_mul,h2]
    unfold B
    rw [mul_assoc (h ^ z.1.val) (S.U ^ z.2.1.val)]
    exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add d1 d2))
      (by rw [natDegree_X_pow];have:=z.2.2.isLt;omega))
  have good (w:Fin (a+1) × Fin (b+1) × Fin (k+1) ->F) (nz:w ≠ 0):
      (∑ z,C (w z)*B z) ≠ 0:=by
    intro hz
    let r (i:Fin (a+1)) (j:Fin (b+1)):F[X]:=row (fun t:Fin (k+1)=>w (i,j,t))
    have van:(∑ i,∑ j,r i j*h ^ i.val*S.U ^ j.val*(S.e ^ (2 ^ e)) ^ (b -j.val))=0:=by
      rw [<-hz,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl;intro i _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl;intro j _
      unfold r row
      rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl;intro t _
      unfold B;ring
    have zr:=EHw r (fun _ _=>BYu _) van
    apply nz;funext ⟨i,j,t⟩
    exact row_zero (fun t:Fin (k+1)=>w (i,j,t)) (zr i j) t
  have cnt:(a*c+k+1)*mult<Fintype.card (Fin (a+1) × Fin (b+1) × Fin (k+1)):=by
    simpa only [Fintype.card_prod,Fintype.card_fin] using Bdr
  obtain ⟨Q,qn,qd,MG⟩:=BhN S B a (b*S.ℓ) (a*c+k) mult _ pk deg good
    (by rw [f.len];exact hml) cnt
  have hdiv:a*D+b*S.U.natDegree+k<((a*D+b*S.U.natDegree+k)/mult+1)*mult:=by
    rw [add_mul,one_mul,Nat.mul_comm _ mult]
    have h1:=Nat.div_add_mod (a*D+b*S.U.natDegree+k) mult
    have h2:=Nat.mod_lt (a*D+b*S.U.natDegree+k) hm
    omega
  have bound:Cut S ((a*D+b*S.U.natDegree+k)/mult):=⟨mult,hm,Q,qn,qd.trans_lt hdiv,MG⟩
  exact (Nat.mul_le_mul_left mult (BMD bound rt)).trans (Nat.mul_div_le _ _)
private abbrev LP (q:ℕ) (e r L:F[X]):Prop:=
  ∀ a b c d f g h i j:F[X],
    a ^ q*e ^ 2+b ^ q*r*e+c ^ q*r ^ 2+d ^ q*L*e ^ 2+f ^ q*L*r*e+
      g ^ q*L*r ^ 2+h ^ q*L ^ 2*e ^ 2+i ^ q*L ^ 2*r*e+j ^ q*L ^ 2*r ^ 2=0 ->
    a=0/\ b=0/\ c=0/\ d=0/\ f=0/\ g=0/\ h=0/\ i=0/\ j=0
def Independent (e r L:F[X]):Prop:=
  ∀ a b c d f g h i j:F[X],
    a ^ 256*e ^ 2+b ^ 256*r*e+c ^ 256*r ^ 2+d ^ 256*L*e ^ 2+f ^ 256*L*r*e+
      g ^ 256*L*r ^ 2+h ^ 256*L ^ 2*e ^ 2+i ^ 256*L ^ 2*r*e+j ^ 256*L ^ 2*r ^ 2=0 ->
    a=0/\ b=0/\ c=0/\ d=0/\ f=0/\ g=0/\ h=0/\ i=0/\ j=0
def FC8 (e r L:F[X]):Prop:=
  ∀ a b c d f g h i j:F[X],
    a ^ 128*e ^ 2+b ^ 128*r*e+c ^ 128*r ^ 2+d ^ 128*L*e ^ 2+f ^ 128*L*r*e+
      g ^ 128*L*r ^ 2+h ^ 128*L ^ 2*e ^ 2+i ^ 128*L ^ 2*r*e+j ^ 128*L ^ 2*r ^ 2=0 ->
    a=0/\ b=0/\ c=0/\ d=0/\ f=0/\ g=0/\ h=0/\ i=0/\ j=0
private def expand (e r L a b c d f g h i j:F[X]):F[X][X]:=
  C (e ^ 2)*AFa a+C (r*e)*AFa b+C (r ^ 2)*AFa c+
  C (L*e ^ 2)*AFa d+C (L*r*e)*AFa f+C (L*r ^ 2)*AFa g+
  C (L ^ 2*e ^ 2)*AFa h+C (L ^ 2*r*e)*AFa i+C (L ^ 2*r ^ 2)*AFa j
private theorem Lw (e:ℕ) [PerfectRing F 2] {ep r L:F[X]} (ind:LP (2 ^ e) ep r L)
    (a b c d f g h i j:F[X])
    (van:(X+C X) ^ (2 ^ e)∣expand ep r L a b c d f g h i j):
    a=0/\ b=0/\ c=0/\ d=0/\ f=0/\ g=0/\ h=0/\ i=0/\ j=0:=by
  have hq0:(2 ^ e:ℕ) ≠ 0:=pow_ne_zero e (by decide)
  have pass (t:ℕ):
      residue (2 ^ e) t a=0/\ residue (2 ^ e) t b=0/\ residue (2 ^ e) t c=0/\
      residue (2 ^ e) t d=0/\ residue (2 ^ e) t f=0/\ residue (2 ^ e) t g=0/\
      residue (2 ^ e) t h=0/\ residue (2 ^ e) t i=0/\ residue (2 ^ e) t j=0:=by
    have z:=L9 e t van
    simp only [expand,K9,eval_add,L8] at z
    obtain ⟨a',ha⟩:=K2 e t a;obtain ⟨b',hb⟩:=K2 e t b;obtain ⟨c',hc⟩:=K2 e t c
    obtain ⟨d',hd⟩:=K2 e t d;obtain ⟨f',hf⟩:=K2 e t f;obtain ⟨g',hg⟩:=K2 e t g
    obtain ⟨h',hh⟩:=K2 e t h;obtain ⟨i',hi⟩:=K2 e t i;obtain ⟨j',hj⟩:=K2 e t j
    rw [ha,hb,hc,hd,hf,hg,hh,hi,hj] at z ⊢
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=ind a' b' c' d' f' g' h' i' j' (by
      apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R:=F)))
      linear_combination z)
    simp [zero_pow hq0]
  have eq (v:F[X]) (z:∀ t,residue (2 ^ e) t v=0):v=0:=by
    ext n;simpa using congrArg (fun p:F[X]=>p.coeff n) (z (n % 2 ^ e))
  exact ⟨eq a (fun t=>(pass t).1),eq b (fun t=>(pass t).2.1),eq c (fun t=>(pass t).2.2.1),
    eq d (fun t=>(pass t).2.2.2.1),eq f (fun t=>(pass t).2.2.2.2.1),
    eq g (fun t=>(pass t).2.2.2.2.2.1),eq h (fun t=>(pass t).2.2.2.2.2.2.1),
    eq i (fun t=>(pass t).2.2.2.2.2.2.2.1),eq j (fun t=>(pass t).2.2.2.2.2.2.2.2)⟩
private theorem ident {e:F[X]} (w:Fin 3 ->Fin 3 ->F[X]) (hh:BBq h) (ll:BBq l):
    taylorAlgHom X (K3 2 2 w e p h l)=
    expand e (e*h+p) l
      (w 0 0+w 1 0*h+w 2 0*h ^ 2+w 0 1*l+w 1 1*h*l+w 2 1*h ^ 2*l+w 0 2*l ^ 2+w 1 2*h*l ^ 2+w 2 2*h ^ 2*l ^ 2)
      (w 1 0+w 1 1*l+w 1 2*l ^ 2) (w 2 0+w 2 1*l+w 2 2*l ^ 2)
      (w 0 1+w 1 1*h+w 2 1*h ^ 2) (w 1 1) (w 2 1)
      (w 0 2+w 1 2*h+w 2 2*h ^ 2) (w 1 2) (w 2 2):=by
  have ct (v:F[X]):taylorAlgHom X (C v)=C v:=taylor_C _ _
  simp only [K3,Nat.reduceAdd,map_sum,map_mul,map_add,map_pow,ct,DUY,Bjy _ hh,Bjy _ ll,
    Fin.sum_univ_three,Fin.val_zero,Fin.val_one,Fin.val_two,Nat.sub_zero,
    show (2:ℕ) -1=1 by decide,Nat.sub_self,pow_zero,pow_one,mul_one]
  simp only [expand,AFa,map_add,map_mul,map_pow,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_pow,add_pow_char _ _ 2]
  ring_nf
  simp only [CharTwo.two_eq_zero,mul_zero,add_zero,zero_add]
private theorem K6 (e D:ℕ) [PerfectRing F 2] {R:Finset F} (f:Frame S (2 ^ e) D h l p)
    (rt:A0L S R) (c k:ℕ) (Qm:k+2*c<R.card) (de:S.e.natDegree<=c) (dp:p.natDegree<=c)
    (ind:LP (2 ^ e) S.e (S.e*h+p) l)
    (w:Fin 3 ->Fin 3 ->F[X]) (dw:∀ i j,(w i j).natDegree<=k)
    (van:(∑ i,∑ j,w i j*h ^ i.val*S.U ^ j.val*(S.e ^ (2 ^ e)) ^ (2 -j.val))=0):
    ∀ i j,w i j=0:=by
  have dv:=L5 (2 ^ e) (K3 2 2 w S.e p h l) ((L7 dw de dp).trans_lt Qm)
    (fun x hx=>L6 e D 2 2 f van x (rt _ hx))
  rw [ident w f.high f.low] at dv
  obtain ⟨a,b,c0,d,u,v,g,i,j⟩:=Lw e ind _ _ _ _ _ _ _ _ _ dv
  simp only [u,v,i,j,zero_mul,add_zero] at b c0 d g
  simp only [u,v,i,j,b,c0,d,g,zero_mul,add_zero] at a
  intro s t
  fin_cases s<;>fin_cases t<;>first | exact a | exact b | exact c0 | exact d | exact u | exact v | exact g | exact i | exact j
theorem M2S [PerfectRing F 2] {R:Finset F} (f:Frame S 256 8192 h l p)
    (rt:A0L S R) (dh:h.natDegree=8192) (lo:8192<=S.U.natDegree) (hi:S.U.natDegree<=14975)
    (ind:Independent S.e (S.e*h+p) l):
    8*R.card<=17312+2*S.U.natDegree:=by
  by_cases small:R.card<=1044
  . omega
  have top:=f.top
  have h1:=K5 8 8192 2 2 58 928 8 f rt dh (by decide) (by omega) (by omega) (by decide) (by decide) (by decide)
    (K6 8 8192 f rt 58 928 (by omega) (by omega) (by omega) ind)
  omega
theorem X7 [PerfectRing F 2] {R:Finset F} (f:Frame S 256 8192 h l p)
    (rt:A0L S R) (dh:h.natDegree=8192) (lo:8192<=S.U.natDegree) (hi:S.U.natDegree<=14080)
    (ind:Independent S.e (S.e*h+p) l):
    3*R.card<=4550+S.U.natDegree:=by
  have step:=M2S f rt dh lo (by omega) ind;omega
theorem FpW [PerfectRing F 2] {R:Finset F} (f:Frame S 256 8192 h l p)
    (rt:A0L S R) (dh:h.natDegree=8192) (lo:8192<=S.U.natDegree) (hi:S.U.natDegree<=14976)
    (ind:Independent S.e (S.e*h+p) l):
    8*R.card<=17312+2*S.U.natDegree:=by
  by_cases small:R.card<=1044
  . omega
  have top:=f.top
  have h1:=K5 8 8192 2 2 58 928 8 f rt dh (by decide) (by omega) (by omega) (by decide) (by decide) (by decide)
    (K6 8 8192 f rt 58 928 (by omega) (by omega) (by omega) ind)
  omega
theorem Okd [PerfectRing F 2] {R:Finset F} (f:Frame S 256 8192 h l p)
    (rt:A0L S R) (dh:h.natDegree=8192) (lo:8192<=S.U.natDegree) (hi:S.U.natDegree<=9856)
    (ind:Independent S.e (S.e*h+p) l):
    4*R.card<=8496+S.U.natDegree:=by
  by_cases small:R.card<=1044
  . omega
  have top:=f.top
  have h1:=K5 8 8192 2 2 38 608 8 f rt dh (by decide) (by omega) (by omega) (by decide) (by decide) (by decide)
    (K6 8 8192 f rt 38 608 (by omega) (by omega) (by omega) ind)
  omega
theorem EGk [PerfectRing F 2] {R:Finset F} (f:Frame S 256 8192 h l p)
    (rt:A0L S R) (dh:h.natDegree=8192)
    (ind:Independent S.e (S.e*h+p) l):
    128*R.card<=262144+33*S.U.natDegree:=by
  let c:=S.U.natDegree/256
  by_cases small:R.card<=18*c
  . unfold c at small;omega
  have top:=f.top
  have h1:=K5 8 8192 2 2 c (16*c) 8 f rt dh (by decide) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by omega)
    (K6 8 8192 f rt c (16*c) (by omega) (by unfold c;omega) (by unfold c;omega) ind)
  unfold c at h1;omega
theorem EV9 [PerfectRing F 2] {R:Finset F} (f:Frame S 128 16384 h l p)
    (rt:A0L S R) (dh:h.natDegree=16384)
    (ind:FC8 S.e (S.e*h+p) l):
    64*R.card<=262144+17*S.U.natDegree:=by
  let c:=S.U.natDegree/128
  by_cases small:R.card<=18*c
  . unfold c at small;omega
  have top:=f.top
  have h1:=K5 7 16384 2 2 c (16*c) 8 f rt dh (by decide) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by omega)
    (K6 7 16384 f rt c (16*c) (by omega) (by unfold c;omega) (by unfold c;omega) ind)
  unfold c at h1;omega
private abbrev Lg (q:ℕ) (e r L:F[X]):Prop:=
  ∀ a b c d f g h i:F[X],
    a ^ q*e ^ 3+b ^ q*r*e ^ 2+c ^ q*r ^ 2*e+d ^ q*r ^ 3+
      f ^ q*L*e ^ 3+g ^ q*L*r*e ^ 2+h ^ q*L*r ^ 2*e+i ^ q*L*r ^ 3=0 ->
    a=0/\ b=0/\ c=0/\ d=0/\ f=0/\ g=0/\ h=0/\ i=0
def u56 (e r L:F[X]):Prop:=
  ∀ a b c d f g h i:F[X],
    a ^ 256*e ^ 3+b ^ 256*r*e ^ 2+c ^ 256*r ^ 2*e+d ^ 256*r ^ 3+
      f ^ 256*L*e ^ 3+g ^ 256*L*r*e ^ 2+h ^ 256*L*r ^ 2*e+i ^ 256*L*r ^ 3=0 ->
    a=0/\ b=0/\ c=0/\ d=0/\ f=0/\ g=0/\ h=0/\ i=0
def OuY (e r L:F[X]):Prop:=
  ∀ a b c d f g h i:F[X],
    a ^ 128*e ^ 3+b ^ 128*r*e ^ 2+c ^ 128*r ^ 2*e+d ^ 128*r ^ 3+
      f ^ 128*L*e ^ 3+g ^ 128*L*r*e ^ 2+h ^ 128*L*r ^ 2*e+i ^ 128*L*r ^ 3=0 ->
    a=0/\ b=0/\ c=0/\ d=0/\ f=0/\ g=0/\ h=0/\ i=0
private def Kj (e r L a b c d f g h i:F[X]):F[X][X]:=
  C (e ^ 3)*AFa a+C (r*e ^ 2)*AFa b+C (r ^ 2*e)*AFa c+C (r ^ 3)*AFa d+
  C (L*e ^ 3)*AFa f+C (L*r*e ^ 2)*AFa g+C (L*r ^ 2*e)*AFa h+C (L*r ^ 3)*AFa i
private theorem Lo (e:ℕ) [PerfectRing F 2] {ep r L:F[X]} (ind:Lg (2 ^ e) ep r L)
    (a b c d f g h i:F[X])
    (van:(X+C X) ^ (2 ^ e)∣Kj ep r L a b c d f g h i):
    a=0/\ b=0/\ c=0/\ d=0/\ f=0/\ g=0/\ h=0/\ i=0:=by
  have hq0:(2 ^ e:ℕ) ≠ 0:=pow_ne_zero e (by decide)
  have pass (t:ℕ):
      residue (2 ^ e) t a=0/\ residue (2 ^ e) t b=0/\ residue (2 ^ e) t c=0/\
      residue (2 ^ e) t d=0/\ residue (2 ^ e) t f=0/\ residue (2 ^ e) t g=0/\
      residue (2 ^ e) t h=0/\ residue (2 ^ e) t i=0:=by
    have z:=L9 e t van
    simp only [Kj,K9,eval_add,L8] at z
    obtain ⟨a',ha⟩:=K2 e t a;obtain ⟨b',hb⟩:=K2 e t b;obtain ⟨c',hc⟩:=K2 e t c
    obtain ⟨d',hd⟩:=K2 e t d;obtain ⟨f',hf⟩:=K2 e t f;obtain ⟨g',hg⟩:=K2 e t g
    obtain ⟨h',hh⟩:=K2 e t h;obtain ⟨i',hi⟩:=K2 e t i
    rw [ha,hb,hc,hd,hf,hg,hh,hi] at z ⊢
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=ind a' b' c' d' f' g' h' i' (by
      apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R:=F)))
      linear_combination z)
    simp [zero_pow hq0]
  have eq (v:F[X]) (z:∀ t,residue (2 ^ e) t v=0):v=0:=by
    ext n;simpa using congrArg (fun p:F[X]=>p.coeff n) (z (n % 2 ^ e))
  exact ⟨eq a (fun t=>(pass t).1),eq b (fun t=>(pass t).2.1),eq c (fun t=>(pass t).2.2.1),
    eq d (fun t=>(pass t).2.2.2.1),eq f (fun t=>(pass t).2.2.2.2.1),
    eq g (fun t=>(pass t).2.2.2.2.2.1),eq h (fun t=>(pass t).2.2.2.2.2.2.1),
    eq i (fun t=>(pass t).2.2.2.2.2.2.2)⟩
private theorem M5 {e:F[X]} (w:Fin 4 ->Fin 2 ->F[X]) (hh:BBq h) (ll:BBq l):
    taylorAlgHom X (K3 3 1 w e p h l)=
    Kj e (e*h+p) l
      (w 0 0+w 1 0*h+w 2 0*h ^ 2+w 3 0*h ^ 3+w 0 1*l+w 1 1*h*l+w 2 1*h ^ 2*l+w 3 1*h ^ 3*l)
      (w 1 0+w 3 0*h ^ 2+w 1 1*l+w 3 1*h ^ 2*l)
      (w 2 0+w 3 0*h+w 2 1*l+w 3 1*h*l)
      (w 3 0+w 3 1*l)
      (w 0 1+w 1 1*h+w 2 1*h ^ 2+w 3 1*h ^ 3)
      (w 1 1+w 3 1*h ^ 2) (w 2 1+w 3 1*h) (w 3 1):=by
  have ct (v:F[X]):taylorAlgHom X (C v)=C v:=taylor_C _ _
  simp only [K3,Nat.reduceAdd,map_mul,map_add,map_pow,ct,DUY,Bjy _ hh,Bjy _ ll,
    Fin.sum_univ_four,Fin.sum_univ_two,Fin.val_zero,Fin.val_one,Fin.val_two,
    show (3:Fin 4).val=3 by rfl,Nat.sub_zero,
    show (3:ℕ) -1=2 by decide,show (3:ℕ) -2=1 by decide,Nat.sub_self,pow_zero,pow_one,mul_one]
  have AMB (x y:F[X][X]):(x+y) ^ 3=x ^ 3+x ^ 2*y+x*y ^ 2+y ^ 3:=by
    rw [pow_succ,add_pow_char _ _ 2];ring
  simp only [Kj,AFa,map_add,map_mul,map_pow,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_pow,AMB,add_pow_char _ _ 2]
  ring_nf
  simp only [show (3:F[X][X])=1 by linear_combination (CharTwo.two_eq_zero (R:=F[X][X])),
    CharTwo.two_eq_zero,mul_zero,add_zero,zero_add,mul_one]
private theorem LC (e D:ℕ) [PerfectRing F 2] {R:Finset F} (f:Frame S (2 ^ e) D h l p)
    (rt:A0L S R) (c k:ℕ) (Qm:k+3*c<R.card) (de:S.e.natDegree<=c) (dp:p.natDegree<=c)
    (ind:Lg (2 ^ e) S.e (S.e*h+p) l)
    (w:Fin 4 ->Fin 2 ->F[X]) (dw:∀ i j,(w i j).natDegree<=k)
    (van:(∑ i,∑ j,w i j*h ^ i.val*S.U ^ j.val*(S.e ^ (2 ^ e)) ^ (1 -j.val))=0):
    ∀ i j,w i j=0:=by
  have dv:=L5 (2 ^ e) (K3 3 1 w S.e p h l) ((L7 dw de dp).trans_lt Qm)
    (fun x hx=>L6 e D 3 1 f van x (rt _ hx))
  rw [M5 w f.high f.low] at dv
  obtain ⟨a,b,c0,d,u,v,g,i⟩:=Lo e ind _ _ _ _ _ _ _ _ dv
  simp only [i,zero_mul,add_zero] at d v g
  simp only [i,d,v,g,zero_mul,add_zero] at b c0 u
  simp only [i,d,v,g,b,c0,u,zero_mul,add_zero] at a
  intro s t
  fin_cases s<;>fin_cases t<;>first | exact a | exact b | exact c0 | exact d | exact u | exact v | exact g | exact i
theorem GZV [PerfectRing F 2] {R:Finset F} (f:Frame S 256 8192 h l p)
    (rt:A0L S R) (dh:h.natDegree=8192) (lo:12288<=S.U.natDegree) (hi:S.U.natDegree<=14080)
    (ind:u56 S.e (S.e*h+p) l):
    7*R.card<=25731+S.U.natDegree:=by
  by_cases small:R.card<=1320
  . omega
  have top:=f.top
  have h1:=K5 8 8192 3 1 55 1155 7 f rt dh (by decide) (by omega) (by omega) (by decide) (by decide) (by decide)
    (LC 8 8192 f rt 55 1155 (by omega) (by omega) (by omega) ind)
  omega
theorem M2P [PerfectRing F 2] {R:Finset F} (f:Frame S 256 8192 h l p)
    (rt:A0L S R) (dh:h.natDegree=8192) (lo:12288<=S.U.natDegree) (hi:S.U.natDegree<=14080)
    (ind:u56 S.e (S.e*h+p) l):
    3*R.card<=4550+S.U.natDegree:=by
  have step:=GZV f rt dh lo hi ind;omega
theorem HTN [PerfectRing F 2] {R:Finset F} (f:Frame S 256 8192 h l p)
    (rt:A0L S R) (dh:h.natDegree=8192)
    (ind:u56 S.e (S.e*h+p) l):
    1792*R.card<=6291456+277*S.U.natDegree:=by
  let c:=S.U.natDegree/256
  by_cases small:R.card<=24*c
  . unfold c at small;omega
  have top:=f.top
  have h1:=K5 8 8192 3 1 c (21*c) 7 f rt dh (by decide) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by omega)
    (LC 8 8192 f rt c (21*c) (by omega) (by unfold c;omega) (by unfold c;omega) ind)
  unfold c at h1;omega
theorem LH2 [PerfectRing F 2] {R:Finset F} (f:Frame S 128 16384 h l p)
    (rt:A0L S R) (dh:h.natDegree=16384) (hi:S.U.natDegree<=32768)
    (ind:OuY S.e (S.e*h+p) l):
    896*R.card<=6291456+149*S.U.natDegree:=by
  let c:=S.U.natDegree/128
  by_cases small:R.card<=24*c
  . unfold c at small;omega
  have top:=f.top
  have h1:=K5 7 16384 3 1 c (21*c) 7 f rt dh (by decide) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by omega)
    (LC 7 16384 f rt c (21*c) (by omega) (by unfold c;omega) (by unfold c;omega) ind)
  unfold c at h1;omega
private abbrev LL (q:ℕ) (e r L:F[X]):Prop:=
  ∀ XY AVr AF5 jS AZK c₁ jO Ahd c₂ AGk BiF AtV:F[X],
    XY ^ q*e ^ 2+AVr ^ q*r*e+AF5 ^ q*r ^ 2+
    jS ^ q*L*e ^ 2+AZK ^ q*L*r*e+c₁ ^ q*L*r ^ 2+
    jO ^ q*L ^ 2*e ^ 2+Ahd ^ q*L ^ 2*r*e+c₂ ^ q*L ^ 2*r ^ 2+
    AGk ^ q*L ^ 3*e ^ 2+BiF ^ q*L ^ 3*r*e+AtV ^ q*L ^ 3*r ^ 2=0 ->
    XY=0/\ AVr=0/\ AF5=0/\ jS=0/\ AZK=0/\ c₁=0/\
    jO=0/\ Ahd=0/\ c₂=0/\ AGk=0/\ BiF=0/\ AtV=0
def GR0 (e r L:F[X]):Prop:=
  ∀ XY AVr AF5 jS AZK c₁ jO Ahd c₂ AGk BiF AtV:F[X],
    XY ^ 256*e ^ 2+AVr ^ 256*r*e+AF5 ^ 256*r ^ 2+
    jS ^ 256*L*e ^ 2+AZK ^ 256*L*r*e+c₁ ^ 256*L*r ^ 2+
    jO ^ 256*L ^ 2*e ^ 2+Ahd ^ 256*L ^ 2*r*e+c₂ ^ 256*L ^ 2*r ^ 2+
    AGk ^ 256*L ^ 3*e ^ 2+BiF ^ 256*L ^ 3*r*e+AtV ^ 256*L ^ 3*r ^ 2=0 ->
    XY=0/\ AVr=0/\ AF5=0/\ jS=0/\ AZK=0/\ c₁=0/\
    jO=0/\ Ahd=0/\ c₂=0/\ AGk=0/\ BiF=0/\ AtV=0
def OJl (e r L:F[X]):Prop:=
  ∀ XY AVr AF5 jS AZK c₁ jO Ahd c₂ AGk BiF AtV:F[X],
    XY ^ 128*e ^ 2+AVr ^ 128*r*e+AF5 ^ 128*r ^ 2+
    jS ^ 128*L*e ^ 2+AZK ^ 128*L*r*e+c₁ ^ 128*L*r ^ 2+
    jO ^ 128*L ^ 2*e ^ 2+Ahd ^ 128*L ^ 2*r*e+c₂ ^ 128*L ^ 2*r ^ 2+
    AGk ^ 128*L ^ 3*e ^ 2+BiF ^ 128*L ^ 3*r*e+AtV ^ 128*L ^ 3*r ^ 2=0 ->
    XY=0/\ AVr=0/\ AF5=0/\ jS=0/\ AZK=0/\ c₁=0/\
    jO=0/\ Ahd=0/\ c₂=0/\ AGk=0/\ BiF=0/\ AtV=0
private def K7 (e r L XY AVr AF5 jS AZK c₁ jO Ahd c₂ AGk BiF AtV:F[X]):F[X][X]:=
  C (e ^ 2)*AFa XY+C (r*e)*AFa AVr+C (r ^ 2)*AFa AF5+
  C (L*e ^ 2)*AFa jS+C (L*r*e)*AFa AZK+C (L*r ^ 2)*AFa c₁+
  C (L ^ 2*e ^ 2)*AFa jO+C (L ^ 2*r*e)*AFa Ahd+C (L ^ 2*r ^ 2)*AFa c₂+
  C (L ^ 3*e ^ 2)*AFa AGk+C (L ^ 3*r*e)*AFa BiF+C (L ^ 3*r ^ 2)*AFa AtV
private theorem Lq (e:ℕ) [PerfectRing F 2] {ep r L:F[X]} (ind:LL (2 ^ e) ep r L)
    (XY AVr AF5 jS AZK c₁ jO Ahd c₂ AGk BiF AtV:F[X])
    (van:(X+C X) ^ (2 ^ e)∣K7 ep r L XY AVr AF5 jS AZK c₁ jO Ahd c₂ AGk BiF AtV):
    XY=0/\ AVr=0/\ AF5=0/\ jS=0/\ AZK=0/\ c₁=0/\
    jO=0/\ Ahd=0/\ c₂=0/\ AGk=0/\ BiF=0/\ AtV=0:=by
  have hq0:(2 ^ e:ℕ) ≠ 0:=pow_ne_zero e (by decide)
  have pass (t:ℕ):
      residue (2 ^ e) t XY=0/\ residue (2 ^ e) t AVr=0/\ residue (2 ^ e) t AF5=0/\
      residue (2 ^ e) t jS=0/\ residue (2 ^ e) t AZK=0/\ residue (2 ^ e) t c₁=0/\
      residue (2 ^ e) t jO=0/\ residue (2 ^ e) t Ahd=0/\ residue (2 ^ e) t c₂=0/\
      residue (2 ^ e) t AGk=0/\ residue (2 ^ e) t BiF=0/\ residue (2 ^ e) t AtV=0:=by
    have z:=L9 e t van
    simp only [K7,K9,eval_add,L8] at z
    obtain ⟨x0,hx0⟩:=K2 e t XY;obtain ⟨y0,hy0⟩:=K2 e t AVr;obtain ⟨z0,hz0⟩:=K2 e t AF5
    obtain ⟨x1,hx1⟩:=K2 e t jS;obtain ⟨y1,hy1⟩:=K2 e t AZK;obtain ⟨z1,hz1⟩:=K2 e t c₁
    obtain ⟨x2,hx2⟩:=K2 e t jO;obtain ⟨y2,hy2⟩:=K2 e t Ahd;obtain ⟨z2,hz2⟩:=K2 e t c₂
    obtain ⟨x3,hx3⟩:=K2 e t AGk;obtain ⟨y3,hy3⟩:=K2 e t BiF;obtain ⟨z3,hz3⟩:=K2 e t AtV
    rw [hx0,hy0,hz0,hx1,hy1,hz1,hx2,hy2,hz2,hx3,hy3,hz3] at z ⊢
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=
      ind x0 y0 z0 x1 y1 z1 x2 y2 z2 x3 y3 z3 (by
        apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R:=F)))
        linear_combination z)
    simp [zero_pow hq0]
  have eq (v:F[X]) (z:∀ t,residue (2 ^ e) t v=0):v=0:=by
    ext n;simpa using congrArg (fun p:F[X]=>p.coeff n) (z (n % 2 ^ e))
  exact ⟨eq XY (fun t=>(pass t).1),eq AVr (fun t=>(pass t).2.1),
    eq AF5 (fun t=>(pass t).2.2.1),eq jS (fun t=>(pass t).2.2.2.1),
    eq AZK (fun t=>(pass t).2.2.2.2.1),eq c₁ (fun t=>(pass t).2.2.2.2.2.1),
    eq jO (fun t=>(pass t).2.2.2.2.2.2.1),eq Ahd (fun t=>(pass t).2.2.2.2.2.2.2.1),
    eq c₂ (fun t=>(pass t).2.2.2.2.2.2.2.2.1),eq AGk (fun t=>(pass t).2.2.2.2.2.2.2.2.2.1),
    eq BiF (fun t=>(pass t).2.2.2.2.2.2.2.2.2.2.1),eq AtV (fun t=>(pass t).2.2.2.2.2.2.2.2.2.2.2)⟩
private theorem Ls {e:F[X]} (w:Fin 3 ->Fin 4 ->F[X]) (hh:BBq h) (ll:BBq l):
    taylorAlgHom X (K3 2 3 w e p h l)=
    K7 e (e*h+p) l
      (w 0 0+w 1 0*h+w 2 0*h ^ 2+
       (w 0 1+w 1 1*h+w 2 1*h ^ 2)*l+
       (w 0 2+w 1 2*h+w 2 2*h ^ 2)*l ^ 2+
       (w 0 3+w 1 3*h+w 2 3*h ^ 2)*l ^ 3)
      (w 1 0+w 1 1*l+w 1 2*l ^ 2+w 1 3*l ^ 3)
      (w 2 0+w 2 1*l+w 2 2*l ^ 2+w 2 3*l ^ 3)
      (w 0 1+w 1 1*h+w 2 1*h ^ 2+(w 0 3+w 1 3*h+w 2 3*h ^ 2)*l ^ 2)
      (w 1 1+w 1 3*l ^ 2)
      (w 2 1+w 2 3*l ^ 2)
      (w 0 2+w 1 2*h+w 2 2*h ^ 2+(w 0 3+w 1 3*h+w 2 3*h ^ 2)*l)
      (w 1 2+w 1 3*l)
      (w 2 2+w 2 3*l)
      (w 0 3+w 1 3*h+w 2 3*h ^ 2)
      (w 1 3)
      (w 2 3):=by
  have ct (v:F[X]):taylorAlgHom X (C v)=C v:=taylor_C _ _
  have p3 (a b:F[X][X]):(a+b) ^ 3=a ^ 3+a ^ 2*b+a*b ^ 2+b ^ 3:=by
    rw [pow_succ,add_pow_char _ _ 2];ring
  simp only [K3,Nat.reduceAdd,map_sum,map_mul,map_add,map_pow,ct,DUY,Bjy _ hh,Bjy _ ll,
    Fin.sum_univ_three,Fin.sum_univ_four,Fin.val_zero,Fin.val_one,Fin.val_two,
    show (3:Fin 4).val=3 by decide,Nat.sub_zero,
    show (2:ℕ) -1=1 by decide,Nat.sub_self,pow_zero,pow_one,mul_one,p3]
  simp only [K7,AFa,map_add,map_mul,map_pow,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_pow,add_pow_char _ _ 2]
  ring_nf
  simp only [CharTwo.two_eq_zero,mul_zero,add_zero,zero_add]
private theorem LI (e D:ℕ) [PerfectRing F 2] {R:Finset F} (f:Frame S (2 ^ e) D h l p)
    (rt:A0L S R) (c k:ℕ) (Qm:k+2*c<R.card) (de:S.e.natDegree<=c) (dp:p.natDegree<=c)
    (ind:LL (2 ^ e) S.e (S.e*h+p) l)
    (w:Fin 3 ->Fin 4 ->F[X]) (dw:∀ i j,(w i j).natDegree<=k)
    (van:(∑ i,∑ j,w i j*h ^ i.val*S.U ^ j.val*(S.e ^ (2 ^ e)) ^ (3 -j.val))=0):
    ∀ i j,w i j=0:=by
  have dv:=L5 (2 ^ e) (K3 2 3 w S.e p h l) ((L7 dw de dp).trans_lt Qm)
    (fun x hx=>L6 e D 2 3 f van x (rt _ hx))
  rw [Ls w f.high f.low] at dv
  obtain ⟨a0,b0,c0,a1,b1,c1,a2,b2,c2,a3,b3,c3⟩:=
    Lq e ind _ _ _ _ _ _ _ _ _ _ _ _ dv
  simp only [b3,c3,zero_mul,add_zero] at a3 a2 a1 a0 b2 c2 b1 c1 b0 c0
  simp only [a3,zero_mul,add_zero] at a2 a1 a0
  simp only [b2,c2,zero_mul,add_zero] at a2 a1 a0 b1 c1 b0 c0
  simp only [a2,zero_mul,add_zero] at a1 a0
  simp only [b1,c1,zero_mul,add_zero] at a1 a0 b0 c0
  simp only [a1,b0,c0,zero_mul,add_zero] at a0
  intro s t
  fin_cases s<;>fin_cases t<;>
    first | exact a0 | exact b0 | exact c0 | exact a1 | exact b1 | exact c1 |
            exact a2 | exact b2 | exact c2 | exact a3 | exact b3 | exact c3
theorem FE0 [PerfectRing F 2] {R:Finset F} (f:Frame S 256 8192 h l p)
    (rt:A0L S R) (dh:h.natDegree=8192)
    (ind:GR0 S.e (S.e*h+p) l):
    1408*R.card<=2097152+395*S.U.natDegree:=by
  let c:=S.U.natDegree/256
  by_cases small:R.card<=24*c
  . unfold c at small;omega
  have top:=f.top
  have h1:=K5 8 8192 2 3 c (22*c) 11 f rt dh (by decide) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by omega)
    (LI 8 8192 f rt c (22*c) (by omega) (by unfold c;omega) (by unfold c;omega) ind)
  unfold c at h1;omega
theorem Iaj [PerfectRing F 2] {R:Finset F} (f:Frame S 128 16384 h l p)
    (rt:A0L S R) (dh:h.natDegree=16384)
    (ind:OJl S.e (S.e*h+p) l):
    704*R.card<=2097152+203*S.U.natDegree:=by
  let c:=S.U.natDegree/128
  by_cases small:R.card<=24*c
  . unfold c at small;omega
  have top:=f.top
  have h1:=K5 7 16384 2 3 c (22*c) 11 f rt dh (by decide) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by omega)
    (LI 7 16384 f rt c (22*c) (by omega) (by unfold c;omega) (by unfold c;omega) ind)
  unfold c at h1;omega
end
end ProximityPrize.SubmissionBinaryLower.ucG.uvA
