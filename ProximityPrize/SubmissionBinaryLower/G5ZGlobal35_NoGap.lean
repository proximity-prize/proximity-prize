import ProximityPrize.SubmissionBinaryLower.TransferF73
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucG.uvA
open Polynomial ucw uoI ujy
open ProximityPrize.SubmissionBinaryLower.ucG.umz
open scoped BigOperators Classical
local notation (priority := high) "X" => Polynomial.X
/-!
## Part 1: `Grid (3, 5)` Frobenius Interpolation (`uBCD76_35`)
Upgrades `ZGlobal60.uBCD76_34` (`Fin 3 × Fin 4`, `m = 11`, `1408 * card ≤ 2097152 + 395 * Y`)
to `Fin 3 × Fin 5` (`m = 14`), proving:
  `896 * R.card ≤ 1048576 + 263 * S.U.natDegree`
-/
section Grid35
variable {F : Type} [Field F] [CharP F 2]
private theorem uq5_35 [PerfectRing F 2] (i:ℕ) (p:F[X]) :
 ∃ q:F[X],residue 256 i p=Polynomial.X ^ i*q ^ 256:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq =>
  obtain ⟨a,ea⟩:=hp
  obtain ⟨b,eb⟩:=hq
  exact ⟨a+b,by rw [residue_add,ea,eb,show (256:ℕ)=2 ^ 8 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c =>
  by_cases eq:n % 256=i
  ·have h:residue 256 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    ·subst j;simp [coeff_residue,eq]
    ·simp [coeff_residue,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[8]) c
   have d:z ^ 256=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 8
   refine ⟨C z*Polynomial.X ^ (n / 256),?_⟩
   rw [h,<- C_mul_X_pow_eq_monomial,mul_pow,<- map_pow,d,<- pow_mul,mul_left_comm,<- pow_add,
    show i+n / 256*256=n by omega]
  ·refine ⟨0,?_⟩
   rw [zero_pow (by decide:(256:ℕ) ≠ 0),mul_zero]
   ext j
   by_cases k:n=j
   ·subst j;simp [coeff_residue,eq]
   ·simp [coeff_residue,coeff_monomial,k]
private def project35 (i:ℕ) (p:F[X][X]):F[X][X]:=
 AddMonoidAlgebra.ofCoeff (p.coeff.filter (fun n => n % 256=i))
private theorem coeff_project35 (i:ℕ) (p:F[X][X]) (n:ℕ) :
 (project35 i p).coeff n=if n % 256=i then p.coeff n else 0:=by
 rw [project35,AddMonoidAlgebra.coeff_ofCoeff,Finsupp.filter_apply]
private theorem project35_add (i:ℕ) (p q:F[X][X]) :
 project35 i (p+q)=project35 i p+project35 i q:=by
 ext n;simp only [coeff_project35,coeff_add];split_ifs <;> simp
private theorem project35_C_mul (i:ℕ) (a:F[X]) (p:F[X][X]) :
 project35 i (C a*p)=C a*project35 i p:=by
 ext n;simp only [coeff_project35,coeff_C_mul];split_ifs <;> simp
private theorem project35_X_pow (i:ℕ) (p:F[X][X]) :
 project35 i (X ^ 256*p)=X ^ 256*project35 i p:=by
 ext n;simp only [coeff_project35,coeff_X_pow_mul'];split_ifs <;> simp <;> omega
private theorem project35_dvd (i:ℕ) {p:F[X][X]} (dv:(X+C X) ^ 256 ∣ p) :
 (project35 i p).eval X=0:=by
 obtain ⟨v,rfl⟩:=dv
 rw [show (256:ℕ)=2 ^ 8 by decide,add_pow_char_pow _ _ 2,show (2:ℕ) ^ 8=256 by decide,
  add_mul,<- map_pow,project35_add,project35_X_pow,project35_C_mul]
 simp [CharTwo.add_self_eq_zero]
private theorem project35_here (i:ℕ) (p a:F[X]) :
 (project35 i (C a*here p)).eval X=a*residue 256 i p:=by
 have eq:project35 i (here p)=here (residue 256 i p):=by
  ext n;simp only [coeff_project35,here,coeff_map,coeff_residue];split_ifs <;> simp
 rw [project35_C_mul,eq,eval_mul,eval_C,here,eval_map,eval₂_C_X]
private theorem swapHere35 (p:F[X]):Bivariate.swap (here p)=C p:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq => simp only [here,Polynomial.map_add,map_add] at *;rw [hp,hq]
 | monomial j x =>
  rw [<- C_mul_X_pow_eq_monomial]
  simp only [here,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
   map_mul,map_pow,Bivariate.swap_C_C,Bivariate.swap_Y]
private theorem swapStep35 (p:F[X]):Bivariate.swap (step p)=step p:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq => simp only [step,here,Polynomial.map_add,add_comp,map_add] at *;rw [hp,hq]
 | monomial j x =>
  rw [<- C_mul_X_pow_eq_monomial]
  simp only [step,here,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
   mul_comp,C_comp,pow_comp,X_comp,map_mul,map_pow,map_add,Bivariate.swap_C_C,Bivariate.swap_Y,
   Bivariate.swap_C,add_comm]
private theorem swapCoeff35 (p:F[X][X]) (i j:ℕ) :
 ((Bivariate.swap p).coeff i).coeff j=(p.coeff j).coeff i:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
 | monomial n p =>
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
  | monomial m c =>
   rw [Bivariate.swap_monomial_monomial]
   by_cases hi:m=i <;> by_cases hj:n=j <;> simp [coeff_monomial,Finsupp.single_apply, *]
private theorem allShift35 {R:Finset F} (P:F[X][X])
 (small:(Bivariate.swap P).natDegree < R.card)
 (zero : ∀ x ∈ R,X ^ 256 ∣ P.map (evalRingHom x)) :
 (X+C X) ^ 256 ∣ taylorAlgHom X P:=by
 have u:X ^ 256 ∣ P:=by
  apply X_pow_dvd_iff.mpr
  intro j hj
  apply vanish_on _ R
  ·apply lt_of_le_of_lt _ small
   apply natDegree_le_iff_coeff_eq_zero.mpr
   intro i hi
   rw [<- swapCoeff35,coeff_eq_zero_of_natDegree_lt hi,coeff_zero]
  ·intro x hx
   have h:=X_pow_dvd_iff.mp (zero x hx) j hj
   simpa using h
 simpa using _root_.map_dvd (taylorAlgHom X) u
private theorem undo35 (p:F[X]):taylorAlgHom X (step p)=here p:=by
 change taylor X (taylor X (here p))=_
 rw [taylor_taylor,CharTwo.add_self_eq_zero,taylor_zero]
private theorem spread35 (p:F[X]) (add:AddPoly p) :
 taylorAlgHom X (here p)=C p+here p:=by
 have a:=add (F[X][X]) (C.comp C) (C X) X
 have b:eval₂RingHom ((C:F[X] →+* F[X][X]).comp C) (C X)=
  C.comp (RingHom.id F[X]):=by ext <;> simp
 have c:eval₂RingHom ((C:F[X] →+* F[X][X]).comp C) X=mapRingHom C:=by ext <;> simp
 have d:eval₂RingHom ((C:F[X] →+* F[X][X]).comp C) (C X+X)=
  (taylorAlgHom X).toRingHom.comp (mapRingHom C):=by
  have et (v:F[X][X]):(taylorAlgHom X) v=taylor X v:=rfl
  ext <;> simp [et,taylor_apply,add_comm]
 exact (DFunLike.congr_fun d p).symm.trans (a.trans
  (congrArg₂ (· + ·) (DFunLike.congr_fun b p) (DFunLike.congr_fun c p)))
variable {S : Source F} {p h l : F[X]}
private def loc35 (w:Fin 3->Fin 5->F[X]) (e p h l:F[X]):F[X][X]:=
 ∑ i,∑ j,step (w i j)*(C e*here h+C p) ^ i.val*C e ^ (2-i.val)*here l ^ j.val
private theorem loc35_deg {w:Fin 3->Fin 5->F[X]} {e:F[X]} {k d:ℕ}
 (dw : ∀ i j,(w i j).natDegree<=k) (de:e.natDegree<=d) (dp:p.natDegree<=d) :
 (Bivariate.swap (loc35 w e p h l)).natDegree<=k+2*d:=by
 simp only [loc35,map_sum,map_mul,map_add,map_pow,swapStep35,swapHere35,Bivariate.swap_C]
 apply natDegree_sum_le_of_forall_le;intro i _
 apply natDegree_sum_le_of_forall_le;intro j _
 have m:(here e*C h+here p).natDegree<=d:=
  (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans
   (by rw [natDegree_C,add_zero];exact (here_deg e).trans de)) ((here_deg p).trans dp))
 apply natDegree_mul_le.trans
 rw [natDegree_pow,natDegree_C,mul_zero,add_zero]
 apply natDegree_mul_le.trans
 rw [natDegree_pow]
 apply (Nat.add_le_add natDegree_mul_le (Nat.mul_le_mul_left _ ((here_deg e).trans de))).trans
 rw [natDegree_pow]
 apply (Nat.add_le_add_right (Nat.add_le_add ((step_deg _).trans (dw i j)) (Nat.mul_le_mul_left _ m)) _).trans
 rw [add_assoc,<- add_mul,show i.val+(2-i.val)=2 by omega]
private theorem evalLoc35 {A:Type} [CommRing A] (σ : F →+* A) (x y:A)
 (w:Fin 3->Fin 5->F[X]) (e p h l:F[X]) :
 see σ y x (loc35 w e p h l)=
 ∑ i,∑ j,(w i j).eval₂ σ (x+y)*(e.eval₂ σ x*h.eval₂ σ y+p.eval₂ σ x) ^ i.val *
  (e.eval₂ σ x) ^ (2-i.val)*(l.eval₂ σ y) ^ j.val:=by
 simp only [loc35,map_sum,map_mul,map_add,map_pow,see_here,see_step,see_eval,add_comm]
private theorem loc35_zero {w:Fin 3->Fin 5->F[X]} (f:Frame S 256 8192 h l p)
 (rel:(∑ i,∑ j,w i j*h ^ i.val*S.U ^ j.val*(S.e ^ 256) ^ (4-j.val))=0)
 (x:F) (hx:S.J.eval x=0/\S.U.eval x=0/\S.e.eval x ≠ 0) :
 X ^ 256 ∣ (loc35 w S.e p h l).map (evalRingHom x):=by
 let I:=Ideal.span ({(X:F[X]) ^ 256}:Set F[X])
 let A:=F[X] ⧸ I
 let q:F[X] →+* A:=Ideal.Quotient.mk I
 rw [<- Ideal.mem_span_singleton,<- Ideal.Quotient.eq_zero_iff_mem]
 change q _=0
 rcases subsingleton_or_nontrivial A with hs | ht
 ·exact Subsingleton.elim _ _
 letI:Nontrivial A:=ht
 let σ : F →+* A:=q.comp C
 let y:=q X
 let a:=σ x
 haveI:CharP A 2:=charP_of_injective_ringHom σ.injective 2
 have nil:y ^ (2 ^ 8)=0:=by
  unfold y;rw [<- map_pow]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have ev (t:F[X]):t.eval₂ σ a=σ (t.eval x):=eval₂_at_apply _ _
 have hu:IsUnit (S.e.eval₂ σ a):=by rw [ev];exact (isUnit_iff_ne_zero.mpr hx.2.2).map σ
 have hj:S.e.eval₂ σ a*h.eval₂ σ a=p.eval₂ σ a:=by
  have z:S.J.eval₂ σ a=0:=by rw [ev,hx.1,map_zero]
  rw [f.ej,eval₂_add,eval₂_mul,mul_comm] at z
  simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
 have hh:S.e.eval₂ σ a*h.eval₂ σ y+p.eval₂ σ a=S.e.eval₂ σ a*h.eval₂ σ (a+y):=by
  rw [f.high A σ a y,<- hj,mul_add,add_comm]
 have u:S.U.eval₂ σ (a+y)=l.eval₂ σ y*(S.e.eval₂ σ a) ^ 256:=by
  have z:S.U.eval₂ σ a=0:=by rw [ev,hx.2.1,map_zero]
  rw [f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow] at z
  rw [f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,f.low A σ a y,
   show (256:ℕ)=2 ^ 8 by decide,step_pow σ a y 8 nil,step_pow σ a y 8 nil]
  linear_combination z
 have evQ:(q.comp (mapRingHom (evalRingHom x)))=(see σ y a):=by
  ext <;> simp [see,σ,a,y]
 change (q.comp (mapRingHom (evalRingHom x))) (loc35 w S.e p h l)=0
 rw [evQ,evalLoc35,hh]
 apply (hu.pow 1024).mul_right_inj.mp
 rw [mul_zero]
 have vv:=congrArg (eval₂RingHom σ (a+y)) rel
 simp only [map_zero,map_sum,map_mul,map_pow,coe_eval₂RingHom,u,
  show (256:ℕ)=2 ^ 8 by decide,step_pow σ a y 8 nil] at vv
 rw [<- mul_zero ((S.e.eval₂ σ a) ^ 2),<- vv]
 simp only [Finset.mul_sum]
 apply Finset.sum_congr rfl;intro i _
 apply Finset.sum_congr rfl;intro j _
 rw [mul_pow,mul_pow]
 have ri:=show i.val+(2-i.val)=2 by omega
 have rj:=show j.val+(4-j.val)=4 by omega
 generalize (S.e.eval₂ σ a)=v
 have i2:v ^ i.val*v ^ (2-i.val)=v ^ 2:=by rw [<- pow_add,ri]
 have j2:(v ^ (2 ^ 8)) ^ j.val*(v ^ (2 ^ 8)) ^ (4-j.val)=v ^ 1024:=by
  rw [<- pow_add,rj,<- pow_mul];rfl
 linear_combination (w i j).eval₂ σ (a+y)*(h.eval₂ σ (a+y)) ^ i.val*(l.eval₂ σ y) ^ j.val *
  (v ^ 1024*i2-v ^ 2*j2)
def Independent35 (e r L:F[X]):Prop:=
 ∀ a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ a₄ b₄ c₄ : F[X],
  a₀ ^ 256*e ^ 2+b₀ ^ 256*r*e+c₀ ^ 256*r ^ 2 +
  a₁ ^ 256*L*e ^ 2+b₁ ^ 256*L*r*e+c₁ ^ 256*L*r ^ 2 +
  a₂ ^ 256*L ^ 2*e ^ 2+b₂ ^ 256*L ^ 2*r*e+c₂ ^ 256*L ^ 2*r ^ 2 +
  a₃ ^ 256*L ^ 3*e ^ 2+b₃ ^ 256*L ^ 3*r*e+c₃ ^ 256*L ^ 3*r ^ 2 +
  a₄ ^ 256*L ^ 4*e ^ 2+b₄ ^ 256*L ^ 4*r*e+c₄ ^ 256*L ^ 4*r ^ 2=0->
  a₀=0/\b₀=0/\c₀=0/\a₁=0/\b₁=0/\c₁=0/\
  a₂=0/\b₂=0/\c₂=0/\a₃=0/\b₃=0/\c₃=0/\
  a₄=0/\b₄=0/\c₄=0
private def expand35 (e r L a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ a₄ b₄ c₄ : F[X]):F[X][X]:=
 C (e ^ 2)*here a₀ + C (r*e)*here b₀ + C (r ^ 2)*here c₀ +
 C (L*e ^ 2)*here a₁ + C (L*r*e)*here b₁ + C (L*r ^ 2)*here c₁ +
 C (L ^ 2*e ^ 2)*here a₂ + C (L ^ 2*r*e)*here b₂ + C (L ^ 2*r ^ 2)*here c₂ +
 C (L ^ 3*e ^ 2)*here a₃ + C (L ^ 3*r*e)*here b₃ + C (L ^ 3*r ^ 2)*here c₃ +
 C (L ^ 4*e ^ 2)*here a₄ + C (L ^ 4*r*e)*here b₄ + C (L ^ 4*r ^ 2)*here c₄
private theorem kill35 [PerfectRing F 2] {e r L:F[X]} (ind:Independent35 e r L)
 (a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ a₄ b₄ c₄ : F[X])
 (van:(X+C X) ^ 256 ∣ expand35 e r L a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ a₄ b₄ c₄) :
 a₀=0/\b₀=0/\c₀=0/\a₁=0/\b₁=0/\c₁=0/\
 a₂=0/\b₂=0/\c₂=0/\a₃=0/\b₃=0/\c₃=0/\
 a₄=0/\b₄=0/\c₄=0:=by
 have pass (t:ℕ) :
  residue 256 t a₀=0/\residue 256 t b₀=0/\residue 256 t c₀=0/\
  residue 256 t a₁=0/\residue 256 t b₁=0/\residue 256 t c₁=0/\
  residue 256 t a₂=0/\residue 256 t b₂=0/\residue 256 t c₂=0/\
  residue 256 t a₃=0/\residue 256 t b₃=0/\residue 256 t c₃=0/\
  residue 256 t a₄=0/\residue 256 t b₄=0/\residue 256 t c₄=0:=by
  have z:=project35_dvd t van
  simp only [expand35,project35_add,eval_add,project35_here] at z
  obtain ⟨x0,hx0⟩:=uq5_35 t a₀;obtain ⟨y0,hy0⟩:=uq5_35 t b₀;obtain ⟨z0,hz0⟩:=uq5_35 t c₀
  obtain ⟨x1,hx1⟩:=uq5_35 t a₁;obtain ⟨y1,hy1⟩:=uq5_35 t b₁;obtain ⟨z1,hz1⟩:=uq5_35 t c₁
  obtain ⟨x2,hx2⟩:=uq5_35 t a₂;obtain ⟨y2,hy2⟩:=uq5_35 t b₂;obtain ⟨z2,hz2⟩:=uq5_35 t c₂
  obtain ⟨x3,hx3⟩:=uq5_35 t a₃;obtain ⟨y3,hy3⟩:=uq5_35 t b₃;obtain ⟨z3,hz3⟩:=uq5_35 t c₃
  obtain ⟨x4,hx4⟩:=uq5_35 t a₄;obtain ⟨y4,hy4⟩:=uq5_35 t b₄;obtain ⟨z4,hz4⟩:=uq5_35 t c₄
  rw [hx0,hy0,hz0,hx1,hy1,hz1,hx2,hy2,hz2,hx3,hy3,hz3,hx4,hy4,hz4] at z ⊢
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=
   ind x0 y0 z0 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 (by
    apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R:=F)))
    linear_combination z)
  simp
 have eq (v:F[X]) (z : ∀ t,residue 256 t v=0):v=0:=by
  ext n;simpa using congrArg (fun p:F[X] => p.coeff n) (z (n % 256))
 exact ⟨eq a₀ (fun t => (pass t).1),eq b₀ (fun t => (pass t).2.1),
  eq c₀ (fun t => (pass t).2.2.1),eq a₁ (fun t => (pass t).2.2.2.1),
  eq b₁ (fun t => (pass t).2.2.2.2.1),eq c₁ (fun t => (pass t).2.2.2.2.2.1),
  eq a₂ (fun t => (pass t).2.2.2.2.2.2.1),eq b₂ (fun t => (pass t).2.2.2.2.2.2.2.1),
  eq c₂ (fun t => (pass t).2.2.2.2.2.2.2.2.1),eq a₃ (fun t => (pass t).2.2.2.2.2.2.2.2.2.1),
  eq b₃ (fun t => (pass t).2.2.2.2.2.2.2.2.2.2.1),eq c₃ (fun t => (pass t).2.2.2.2.2.2.2.2.2.2.2.1),
  eq a₄ (fun t => (pass t).2.2.2.2.2.2.2.2.2.2.2.2.1),
  eq b₄ (fun t => (pass t).2.2.2.2.2.2.2.2.2.2.2.2.2.1),
  eq c₄ (fun t => (pass t).2.2.2.2.2.2.2.2.2.2.2.2.2.2)⟩
private theorem ident35 {e:F[X]} (w:Fin 3->Fin 5->F[X]) (hh:AddPoly h) (ll:AddPoly l) :
 taylorAlgHom X (loc35 w e p h l)=
 expand35 e (e*h+p) l
  (w 0 0+w 1 0*h+w 2 0*h ^ 2 +
   (w 0 1+w 1 1*h+w 2 1*h ^ 2)*l +
   (w 0 2+w 1 2*h+w 2 2*h ^ 2)*l ^ 2 +
   (w 0 3+w 1 3*h+w 2 3*h ^ 2)*l ^ 3 +
   (w 0 4+w 1 4*h+w 2 4*h ^ 2)*l ^ 4)
  (w 1 0+w 1 1*l+w 1 2*l ^ 2+w 1 3*l ^ 3+w 1 4*l ^ 4)
  (w 2 0+w 2 1*l+w 2 2*l ^ 2+w 2 3*l ^ 3+w 2 4*l ^ 4)
  (w 0 1+w 1 1*h+w 2 1*h ^ 2+(w 0 3+w 1 3*h+w 2 3*h ^ 2)*l ^ 2)
  (w 1 1+w 1 3*l ^ 2)
  (w 2 1+w 2 3*l ^ 2)
  (w 0 2+w 1 2*h+w 2 2*h ^ 2+(w 0 3+w 1 3*h+w 2 3*h ^ 2)*l)
  (w 1 2+w 1 3*l)
  (w 2 2+w 2 3*l)
  (w 0 3+w 1 3*h+w 2 3*h ^ 2)
  (w 1 3)
  (w 2 3)
  (w 0 4+w 1 4*h+w 2 4*h ^ 2)
  (w 1 4)
  (w 2 4):=by
 have ct (v:F[X]):taylorAlgHom X (C v)=C v:=taylor_C _ _
 have p3 (a b:F[X][X]):(a+b) ^ 3=a ^ 3+a ^ 2*b+a*b ^ 2+b ^ 3:=by
  have h2:(2:F[X][X])=0:=CharTwo.two_eq_zero
  have h3:(3:F[X][X])=1:=by linear_combination h2
  calc (a+b) ^ 3=a ^ 3+3*a ^ 2*b+3*a*b ^ 2+b ^ 3:=by ring
   _=a ^ 3+a ^ 2*b+a*b ^ 2+b ^ 3:=by rw [h3];ring
 have p4 (a b:F[X][X]):(a+b) ^ 4=a ^ 4+b ^ 4:=by
  rw [show (4:ℕ)=2 ^ 2 by decide,add_pow_char_pow _ _ 2]
 simp only [loc35,map_sum,map_mul,map_add,map_pow,ct,undo35,spread35 _ hh,spread35 _ ll,
  Fin.sum_univ_three,Fin.sum_univ_five,Fin.val_zero,Fin.val_one,Fin.val_two,
  show (3:Fin 5).val=3 by decide,show (4:Fin 5).val=4 by decide,
  Nat.sub_zero,show (2:ℕ)-1=1 by decide,Nat.sub_self,pow_zero,pow_one,mul_one,p3,p4]
 simp only [expand35,here,map_add,map_mul,map_pow,Polynomial.map_add,Polynomial.map_mul,
  Polynomial.map_pow,add_pow_char _ _ 2]
 ring_nf
 simp only [CharTwo.two_eq_zero,mul_zero,add_zero,zero_add]
private theorem clearGrid35 [PerfectRing F 2] {R:Finset F} (f:Frame S 256 8192 h l p)
 (rt:Joint S R) (c:ℕ) (big:30*c < R.card) (de:S.e.natDegree<=c) (dp:p.natDegree<=c)
 (ind:Independent35 S.e (S.e*h+p) l)
 (w:Fin 3->Fin 5->F[X]) (dw : ∀ i j,(w i j).natDegree<=28*c)
 (van:(∑ i,∑ j,w i j*h ^ i.val*S.U ^ j.val*(S.e ^ 256) ^ (4-j.val))=0) :
 ∀ i j,w i j=0:=by
 have dv:=allShift35 (loc35 w S.e p h l) ((loc35_deg dw de dp).trans_lt (by omega))
  (fun x hx => loc35_zero f van x (rt _ hx))
 rw [ident35 w f.high f.low] at dv
 obtain ⟨a0,b0,c0,a1,b1,c1,a2,b2,c2,a3,b3,c3,a4,b4,c4⟩:=
  kill35 ind _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dv
 simp only [b4,c4,zero_mul,add_zero] at a4 a3 a2 a1 a0 b3 c3 b2 c2 b1 c1 b0 c0
 simp only [a4,zero_mul,add_zero] at a3 a2 a1 a0
 simp only [b3,c3,zero_mul,add_zero] at a3 a2 a1 a0 b2 c2 b1 c1 b0 c0
 simp only [a3,zero_mul,add_zero] at a2 a1 a0
 simp only [b2,c2,zero_mul,add_zero] at a2 a1 a0 b1 c1 b0 c0
 simp only [a2,zero_mul,add_zero] at a1 a0
 simp only [b1,c1,zero_mul,add_zero] at a1 a0 b0 c0
 simp only [a1,b0,c0,zero_mul,add_zero] at a0
 intro s t
 fin_cases s <;> fin_cases t <;>
  first | exact a0 | exact b0 | exact c0 | exact a1 | exact b1 | exact c1 |
   exact a2 | exact b2 | exact c2 | exact a3 | exact b3 | exact c3 |
   exact a4 | exact b4 | exact c4
theorem uBCD76_35 [PerfectRing F 2] {R:Finset F} (f:Frame S 256 8192 h l p)
 (rt:Joint S R) (dh:h.natDegree=8192)
 (ind:Independent35 S.e (S.e*h+p) l) :
 896*R.card<=1048576+263*S.U.natDegree:=by
 let c:=S.U.natDegree / 256
 by_cases small:R.card<=30*c
 ·unfold c at small;omega
 have top:=f.top
 have de:S.e.natDegree<=c:=by unfold c;omega
 have dp:p.natDegree<=c:=by unfold c;omega
 have ax:=f.u4e dh (by decide) c (by omega)
 obtain ⟨_,_,pu,pv⟩:=f.pack le_rfl
 let B (z:Fin 3 × Fin 5 × Fin (28*c+1)):F[X]:=
  h ^ z.1.val*S.U ^ z.2.1.val*(S.e ^ 256) ^ (4-z.2.1.val)*X ^ z.2.2.val
 have pk (z):Packed S 2 (4*S.ℓ) (2*c+28*c) (B z):=by
  have p1:Packed S 2 0 (2*c) (h ^ z.1.val):=by
   have q:=(ax.1.pow (2-z.1.val)).mul (ax.2.pow z.1.val)
   have hz:z.1.val<=2:=by omega
   rw [one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    <- add_mul,Nat.sub_add_cancel hz] at q
   exact q
  have p2:Packed S 0 (4*S.ℓ) 0 (S.U ^ z.2.1.val*(S.e ^ 256) ^ (4-z.2.1.val)):=by
   have q:=(pu.pow z.2.1.val).mul (pv.pow (4-z.2.1.val))
   rw [mul_zero,mul_zero,zero_add,<- add_mul,show z.2.1.val+(4-z.2.1.val)=4 by omega,
    f.len] at q
   rw [f.len];exact q
  simpa only [B,add_zero,zero_add,<- mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
   (c':=2*c+28*c) (by omega)
 have deg (z):(B z).natDegree<=16384+4*S.U.natDegree+28*c:=by
  have d1:(h ^ z.1.val).natDegree<=16384:=by rw [natDegree_pow,dh];omega
  have d2:(S.U ^ z.2.1.val*(S.e ^ 256) ^ (4-z.2.1.val)).natDegree<=4*S.U.natDegree:=by
   apply natDegree_mul_le.trans
   rw [natDegree_pow,natDegree_pow,natDegree_pow]
   apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree<=S.U.natDegree by omega)) _).trans
   rw [<- add_mul,show z.2.1.val+(4-z.2.1.val)=4 by omega]
  unfold B
  rw [mul_assoc (h ^ z.1.val) (S.U ^ z.2.1.val)]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add d1 d2)) (by rw [natDegree_X_pow];omega))
 have good (w:Fin 3 × Fin 5 × Fin (28*c+1)->F) (nz:w ≠ 0) :
  (∑ z,C (w z)*B z) ≠ 0:=by
  intro hz
  let r (i:Fin 3) (j:Fin 5):F[X]:=row (fun t:Fin (28*c+1) => w (i,j,t))
  have van:(∑ i,∑ j,r i j*h ^ i.val*S.U ^ j.val*(S.e ^ 256) ^ (4-j.val))=0:=by
   rw [<- hz,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl;intro i _
   rw [Fintype.sum_prod_type]
   apply Finset.sum_congr rfl;intro j _
   unfold r row
   rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl;intro t _
   unfold B;ring
  have zr:=clearGrid35 f rt c (by omega) de dp ind r (fun _ _ => row_deg _) van
  apply nz;funext ⟨i,j,t⟩
  exact row_zero (fun t:Fin (28*c+1) => w (i,j,t)) (zr i j) t
 have cnt:(2*c+28*c+1)*14 < Fintype.card (Fin 3 × Fin 5 × Fin (28*c+1)):=by
  simp only [Fintype.card_prod,Fintype.card_fin];omega
 obtain ⟨Q,qn,qd,cut⟩:=interpolateWith S B 2 (4*S.ℓ) (2*c+28*c) 14 _ pk deg good
  (by rw [f.len];decide) cnt
 have bound:Cut S ((16384+4*S.U.natDegree+28*c) / 14):=⟨14,by decide,Q,qn,by omega,cut⟩
 have cc:=cut_card bound rt
 unfold c at cc;omega
end Grid35
/-!
## Part 2: `Independent35` for the `H = 64` Narrow62 Polynomials (`uAz7_76_35`)
Proves `Independent35 e (e * linear η high6 + p) (linear η low6)` for all
`p.natDegree < e.natDegree + 32` with `gap ∉ {4, 8, 16}` via the exact BF64 reduction
`coN62 = c1 * coV62 + c2 * coW62 + coN0p62` (`deg(coN0p62) = 8`) and `det = a*g + b*d ≠ 0`.
-/
section Narrow35
def coc1_62:BF64:=elt 0x91e6109993b35a2a
def coc2_62:BF64:=elt 0xe714034d57643d7c
def coN0p62:List BF64:=
 [elt 0x048aa15909fee18a,elt 0xcd99123ed10b1c02,elt 0x084fcfa3af67f5d9,elt 0xd639eff326e6e55e]
private theorem rowN0p62 :
 coN62=plus (plus (scale coc1_62 coV62) (scale coc2_62 coW62)) coN0p62:=by
 decide +kernel
private theorem det62_ne:coa62*cog62+cob62*cod62 ≠ 0:=by
 decide +kernel
private theorem coc2_ne:coc2_62 ≠ 0:=by decide +kernel
private theorem coc1_ne:coc1_62 ≠ 0:=by decide +kernel
variable {F : Type} [Field F] [CharP F 2]
private theorem udn_add {a b:F[X]} (u:udn a) (v:udn b):udn (a+b):=u2Q u v
private theorem udn_mul {a b:F[X]} (u:udn a) (v:udn b):udn (a*b):=uAiU u v
private theorem udn_pow (a:F[X]):udn (a ^ 256):=⟨a,rfl⟩
private theorem ndne {p:F[X]} {n:ℕ} (eq:p.natDegree=n) (h:0 < n):p ≠ 0:=by
 intro z;rw [z,natDegree_zero] at eq;omega
private theorem uAz8_15 {x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 u0 u1 u2:F[X]}
 (p0:udn x0) (p1:udn x1) (p2:udn x2) (p3:udn x3)
 (p4:udn y0) (p5:udn y1) (p6:udn y2) (p7:udn y3)
 (p8:udn z0) (p9:udn z1) (p10:udn z2) (p11:udn z3)
 (p12:udn u0) (p13:udn u1) (p14:udn u2)
 (P:Fin 15->F[X])
 (nn : ∀ j,P j ≠ 0)
 (sep:Function.Injective (fun j:Fin 15 => (P j).natDegree % 256))
 (eq:x0*P 0+x1*P 1+x2*P 2+x3*P 3 +
  y0*P 4+y1*P 5+y2*P 6+y3*P 7 +
  z0*P 8+z1*P 9+z2*P 10+z3*P 11 +
  u0*P 12+u1*P 13+u2*P 14=0) :
 x0=0/\x1=0/\x2=0/\x3=0/\
 y0=0/\y1=0/\y2=0/\y3=0/\
 z0=0/\z1=0/\z2=0/\z3=0/\
 u0=0/\u1=0/\u2=0:=by
 obtain ⟨a0,rfl⟩:=p0;obtain ⟨a1,rfl⟩:=p1;obtain ⟨a2,rfl⟩:=p2;obtain ⟨a3,rfl⟩:=p3
 obtain ⟨b0,rfl⟩:=p4;obtain ⟨b1,rfl⟩:=p5;obtain ⟨b2,rfl⟩:=p6;obtain ⟨b3,rfl⟩:=p7
 obtain ⟨c0,rfl⟩:=p8;obtain ⟨c1,rfl⟩:=p9;obtain ⟨c2,rfl⟩:=p10;obtain ⟨c3,rfl⟩:=p11
 obtain ⟨d0,rfl⟩:=p12;obtain ⟨d1,rfl⟩:=p13;obtain ⟨d2,rfl⟩:=p14
 let w:Fin 15->F[X]:=![a0,a1,a2,a3,b0,b1,b2,b3,c0,c1,c2,c3,d0,d1,d2]
 have hsum:(∑ j:Fin 15,(w j) ^ 256*P j)=0:=by
  rw [show (∑ j:Fin 15,(w j) ^ 256*P j)=
   a0 ^ 256*P 0+a1 ^ 256*P 1+a2 ^ 256*P 2+a3 ^ 256*P 3 +
   b0 ^ 256*P 4+b1 ^ 256*P 5+b2 ^ 256*P 6+b3 ^ 256*P 7 +
   c0 ^ 256*P 8+c1 ^ 256*P 9+c2 ^ 256*P 10+c3 ^ 256*P 11 +
   d0 ^ 256*P 12+d1 ^ 256*P 13+d2 ^ 256*P 14 by
   simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,w,
    Matrix.cons_val_zero,Matrix.cons_val_succ]
   change a0 ^ 256*P 0+(a1 ^ 256*P 1+(a2 ^ 256*P 2+(a3 ^ 256*P 3 +
    (b0 ^ 256*P 4+(b1 ^ 256*P 5+(b2 ^ 256*P 6+(b3 ^ 256*P 7 +
    (c0 ^ 256*P 8+(c1 ^ 256*P 9+(c2 ^ 256*P 10+(c3 ^ 256*P 11 +
    (d0 ^ 256*P 12+(d1 ^ 256*P 13+d2 ^ 256*P 14)))))))))))))=_
   ring]
  exact eq
 have hz:=uCOC w P nn sep hsum
 have h0:a0=0:=hz 0;have h1:a1=0:=hz 1;have h2:a2=0:=hz 2;have h3:a3=0:=hz 3
 have h4:b0=0:=hz 4;have h5:b1=0:=hz 5;have h6:b2=0:=hz 6;have h7:b3=0:=hz 7
 have h8:c0=0:=hz 8;have h9:c1=0:=hz 9;have h10:c2=0:=hz 10;have h11:c3=0:=hz 11
 have h12:d0=0:=hz 12;have h13:d1=0:=hz 13;have h14:d2=0:=hz 14
 simp [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14]
private theorem uBky35 (q v w r:ℕ)
 (hv:v=q+32)
 (hw_lo:q < w) (hw_hi:w < q+64) (hw_ne:w ≠ q+32)
 (hr_lo:q < r) (hr_hi:r < q+32) (hr_ne:r ≠ w) :
 Function.Injective (fun j:Fin 15 =>
  ![q,q+128,q+64,q+192,
   v,128+v,64+v,192+v,
   w,128+w,64+w,192+w,
   r,128+r,64+r] j % 256):=by
 intro i j h
 fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega
private theorem grid62_35 {E L T V W N Q0 a b D G det h:F[X]} {v w r:ℕ}
 (en:E ≠ 0) (dl:L.natDegree=128) (dt:T.natDegree=64)
 (dv:V.natDegree+E.natDegree=v) (dw:W.natDegree=w)
 (dn:N.natDegree<=32) (dq:Q0.natDegree=r)
 (vn:V ≠ 0) (wn:W ≠ 0) (qn:Q0 ≠ 0)
 (hv:v=2*E.natDegree+32)
 (hw_lo:2*E.natDegree < w) (hw_hi:w < 2*E.natDegree+64) (hw_ne:w ≠ 2*E.natDegree+32)
 (hr_lo:2*E.natDegree < r) (hr_hi:r < 2*E.natDegree+32) (hr_ne:r ≠ w)
 (hdomW:N.natDegree+w < 64+r) (hdomV:N.natDegree+v < 64+r)
 (an:a ≠ 0) (detn:det ≠ 0)
 (da:a.natDegree=0) (db:b.natDegree=0) (dD:D.natDegree=0)
 (dG:G.natDegree=0) (ddet:det.natDegree=0) (dh:h.natDegree=0)
 (dahd:(a*h+(D+a*h)).natDegree=0)
 {x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 u0 u1 u2:F[X]}
 (p0:udn x0) (p1:udn x1) (p2:udn x2) (p3:udn x3)
 (p4:udn y0) (p5:udn y1) (p6:udn y2) (p7:udn y3)
 (p8:udn z0) (p9:udn z1) (p10:udn z2) (p11:udn z3)
 (p12:udn u0) (p13:udn u1) (p14:udn u2)
 (eq:x0*E ^ 2+x1*(L*E ^ 2)+x2*(T*E ^ 2)+x3*(L*T*E ^ 2) +
  y0*(V*E)+y1*(L*(V*E)) +
  y2*(T*(V*E)+b*Q0) +
  y3*(L*T*(V*E)+a*Q0+b*L*Q0) +
  z0*W+z1*(L*W) +
  z2*(T*W+G*Q0) +
  z3*(L*T*W+D*Q0+G*L*Q0) +
  u0*Q0 +
  u1*(a*L*Q0+b*T*Q0+N*(V*E)) +
  u2*(det*T*Q0+a*N*W+(a*h+(D+a*h))*N*(V*E))=0) :
 x0=0/\x1=0/\x2=0/\x3=0/\
 y0=0/\y1=0/\y2=0/\y3=0/\
 z0=0/\z1=0/\z2=0/\z3=0/\
 u0=0/\u1=0/\u2=0:=by
 have ln:=ndne dl (by decide)
 have tn:=ndne dt (by decide)
 have e2:=pow_ne_zero 2 en
 have ve:=mul_ne_zero vn en
 have d0:(E ^ 2).natDegree=2*E.natDegree:=natDegree_pow E 2
 have d1:(L*E ^ 2).natDegree=2*E.natDegree+128:=by rw [natDegree_mul ln e2,d0,dl];omega
 have d2:(T*E ^ 2).natDegree=2*E.natDegree+64:=by rw [natDegree_mul tn e2,d0,dt];omega
 have d3:(L*T*E ^ 2).natDegree=2*E.natDegree+192:=by
  rw [natDegree_mul (mul_ne_zero ln tn) e2,natDegree_mul ln tn,d0,dl,dt];omega
 have d4:(V*E).natDegree=v:=by rw [natDegree_mul vn en];omega
 have d5:(L*(V*E)).natDegree=128+v:=by rw [natDegree_mul ln ve,dl,d4]
 have qlow (c:F[X]) (hc:c.natDegree=0):(c*Q0).natDegree<=r:=
  natDegree_mul_le.trans (by omega)
 have lqlow (c:F[X]) (hc:c.natDegree=0):(c*L*Q0).natDegree<=128+r:=by
  have h1:(c*L).natDegree<=128:=natDegree_mul_le.trans (by omega)
  exact natDegree_mul_le.trans (by omega)
 have tqlow (c:F[X]) (hc:c.natDegree=0):(c*T*Q0).natDegree<=64+r:=by
  have h1:(c*T).natDegree<=64:=natDegree_mul_le.trans (by omega)
  exact natDegree_mul_le.trans (by omega)
 have d6:(T*(V*E)+b*Q0).natDegree=64+v:=by
  have h1:(T*(V*E)).natDegree=64+v:=by rw [natDegree_mul tn ve,dt,d4]
  have:=qlow b db
  exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h1
 have d7:(L*T*(V*E)+a*Q0+b*L*Q0).natDegree=192+v:=by
  have h1:(L*T*(V*E)).natDegree=192+v:=by
   rw [natDegree_mul (mul_ne_zero ln tn) ve,natDegree_mul ln tn,dl,dt,d4]
  have h2:=qlow a da;have h3:=lqlow b db
  have h4:(L*T*(V*E)+a*Q0).natDegree=192+v:=
   (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h1
  exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h4
 have d9:(L*W).natDegree=128+w:=by rw [natDegree_mul ln wn,dl,dw]
 have d10:(T*W+G*Q0).natDegree=64+w:=by
  have h1:(T*W).natDegree=64+w:=by rw [natDegree_mul tn wn,dt,dw]
  have:=qlow G dG
  exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h1
 have d11:(L*T*W+D*Q0+G*L*Q0).natDegree=192+w:=by
  have h1:(L*T*W).natDegree=192+w:=by
   rw [natDegree_mul (mul_ne_zero ln tn) wn,natDegree_mul ln tn,dl,dt,dw]
  have h2:=qlow D dD;have h3:=lqlow G dG
  have h4:(L*T*W+D*Q0).natDegree=192+w:=
   (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h1
  exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h4
 have d13:(a*L*Q0+b*T*Q0+N*(V*E)).natDegree=128+r:=by
  have h1:(a*L*Q0).natDegree=128+r:=by
   rw [natDegree_mul (mul_ne_zero an ln) qn,natDegree_mul an ln,da,dl,dq,zero_add]
  have h2:=tqlow b db
  have h3:(N*(V*E)).natDegree<=N.natDegree+v:=natDegree_mul_le.trans (by omega)
  have h4:(a*L*Q0+b*T*Q0).natDegree=128+r:=
   (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h1
  exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h4
 have d14:(det*T*Q0+a*N*W+(a*h+(D+a*h))*N*(V*E)).natDegree=64+r:=by
  have h1:(det*T*Q0).natDegree=64+r:=by
   rw [natDegree_mul (mul_ne_zero detn tn) qn,natDegree_mul detn tn,ddet,dt,dq,zero_add]
  have h2:(a*N*W).natDegree<=N.natDegree+w:=
   natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  have h3:((a*h+(D+a*h))*N*(V*E)).natDegree<=N.natDegree+v:=
   natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  have h4:(det*T*Q0+a*N*W).natDegree=64+r:=
   (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h1
  exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h4
 let P:Fin 15->F[X]:=![
  E ^ 2,L*E ^ 2,T*E ^ 2,L*T*E ^ 2,
  V*E,L*(V*E),T*(V*E)+b*Q0,L*T*(V*E)+a*Q0+b*L*Q0,
  W,L*W,T*W+G*Q0,L*T*W+D*Q0+G*L*Q0,
  Q0,a*L*Q0+b*T*Q0+N*(V*E),
  det*T*Q0+a*N*W+(a*h+(D+a*h))*N*(V*E)]
 have nn : ∀ j:Fin 15,P j ≠ 0:=by
  intro j;fin_cases j
  ·exact e2
  ·exact mul_ne_zero ln e2
  ·exact mul_ne_zero tn e2
  ·exact mul_ne_zero (mul_ne_zero ln tn) e2
  ·exact ve
  ·exact mul_ne_zero ln ve
  ·exact ndne d6 (by omega)
  ·exact ndne d7 (by omega)
  ·exact wn
  ·exact mul_ne_zero ln wn
  ·exact ndne d10 (by omega)
  ·exact ndne d11 (by omega)
  ·exact qn
  ·exact ndne d13 (by omega)
  ·exact ndne d14 (by omega)
 have degs:(fun j:Fin 15 => (P j).natDegree % 256)=
  (fun j:Fin 15 => ![2*E.natDegree,2*E.natDegree+128,2*E.natDegree+64,
   2*E.natDegree+192,v,128+v,64+v,192+v,
   w,128+w,64+w,192+w,r,128+r,64+r] j % 256):=by
  funext j;fin_cases j <;> simp [P,d0,d1,d2,d3,d4,d5,d6,d7,dw,d9,d10,d11,dq,d13,d14]
 refine uAz8_15 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 P nn ?_ eq
 rw [degs]
 exact uBky35 (2*E.natDegree) v w r hv hw_lo hw_hi hw_ne hr_lo hr_hi hr_ne
private theorem tri62_35 {E L T R V W N c1 c2 a b c d g h u j k m n t:F[X]} {v w r:ℕ}
 (en:E ≠ 0) (dl:L.natDegree=128) (dt:T.natDegree=64)
 (dv:V.natDegree+E.natDegree=v) (dw:W.natDegree=w)
 (dn:N.natDegree<=32)
 (dq:(N*E ^ 2+c1*(V*E)+c2*W).natDegree=r)
 (vn:V ≠ 0) (wn:W ≠ 0) (qn:N*E ^ 2+c1*(V*E)+c2*W ≠ 0)
 (hv:v=2*E.natDegree+32)
 (hw_lo:2*E.natDegree < w) (hw_hi:w < 2*E.natDegree+64) (hw_ne:w ≠ 2*E.natDegree+32)
 (hr_lo:2*E.natDegree < r) (hr_hi:r < 2*E.natDegree+32) (hr_ne:r ≠ w)
 (hdomW:N.natDegree+w < 64+r) (hdomV:N.natDegree+v < 64+r)
 (an:a ≠ 0) (detn:a*g+b*d ≠ 0)
 (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
 (dh:h.natDegree=0)
 (pa:udn a) (pb:udn b) (pj:udn j) (pk:udn k) (pm:udn m)
 (pn:udn n) (pc:udn c) (pd:udn d) (pg:udn g) (ph:udn h)
 (pu:udn u) (pt:udn t) (pc1:udn c1) (pc2:udn c2)
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L+t)
 (rv:R=V+(a*L+b*T+c)*E)
 (rw0:R ^ 2=W+h*(V*E)+(d*L+g*T+u)*E ^ 2)
 {x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 z0 z1 z2 z3 z4:F[X]}
 (px0:udn x0) (px1:udn x1) (px2:udn x2) (px3:udn x3) (px4:udn x4)
 (py0:udn y0) (py1:udn y1) (py2:udn y2) (py3:udn y3) (py4:udn y4)
 (pz0:udn z0) (pz1:udn z1) (pz2:udn z2) (pz3:udn z3) (pz4:udn z4)
 (eq:(x0+x1*L+x2*T+x3*L*T+x4*N)*E ^ 2 +
  (y0+y1*L+y2*T+y3*L*T+y4*N)*R*E +
  (z0+z1*L+z2*T+z3*L*T+z4*N)*R ^ 2=0) :
 x0=0/\x1=0/\x2=0/\x3=0/\x4=0/\
 y0=0/\y1=0/\y2=0/\y3=0/\y4=0/\
 z0=0/\z1=0/\z2=0/\z3=0/\z4=0:=by
 let D:=d+a*h
 let G:=g+b*h
 let det:=a*g+b*d
 let Q0:=N*E ^ 2+c1*(V*E)+c2*W
 have dD:D.natDegree=0:=Nat.eq_zero_of_le_zero
  ((natDegree_add_le _ _).trans (max_le dd.le (natDegree_mul_le.trans (by omega))))
 have dG:G.natDegree=0:=Nat.eq_zero_of_le_zero
  ((natDegree_add_le _ _).trans (max_le dg.le (natDegree_mul_le.trans (by omega))))
 have ddet:det.natDegree=0:=Nat.eq_zero_of_le_zero
  ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega))
   (natDegree_mul_le.trans (by omega))))
 have dahd:(a*h+(D+a*h)).natDegree=0:=Nat.eq_zero_of_le_zero
  ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega))
   ((natDegree_add_le _ _).trans (max_le dD.le (natDegree_mul_le.trans (by omega))))))
 have pG:udn G:=udn_add pg (udn_mul pb ph)
 let B0:=a*y0+d*z0;let C0:=b*y0+g*z0
 let B1:=a*y1+d*z1;let C1:=b*y1+g*z1
 let B2:=a*y2+d*z2;let C2:=b*y2+g*z2
 let B3:=a*y3+d*z3;let C3:=b*y3+g*z3
 let B4:=a*y4+d*z4;let C4:=b*y4+g*z4
 let Y0:=y0+h*z0;let Y1:=y1+h*z1;let Y2:=y2+h*z2;let Y3:=y3+h*z3
 have pB0:udn B0:=udn_add (udn_mul pa py0) (udn_mul pd pz0)
 have pC0:udn C0:=udn_add (udn_mul pb py0) (udn_mul pg pz0)
 have pB1:udn B1:=udn_add (udn_mul pa py1) (udn_mul pd pz1)
 have pC1:udn C1:=udn_add (udn_mul pb py1) (udn_mul pg pz1)
 have pB2:udn B2:=udn_add (udn_mul pa py2) (udn_mul pd pz2)
 have pC2:udn C2:=udn_add (udn_mul pb py2) (udn_mul pg pz2)
 have pB3:udn B3:=udn_add (udn_mul pa py3) (udn_mul pd pz3)
 have pC3:udn C3:=udn_add (udn_mul pb py3) (udn_mul pg pz3)
 have pB4:udn B4:=udn_add (udn_mul pa py4) (udn_mul pd pz4)
 have pC4:udn C4:=udn_add (udn_mul pb py4) (udn_mul pg pz4)
 have pY0:udn Y0:=udn_add py0 (udn_mul ph pz0)
 have pY1:udn Y1:=udn_add py1 (udn_mul ph pz1)
 have pY2:udn Y2:=udn_add py2 (udn_mul ph pz2)
 have pY3:udn Y3:=udn_add py3 (udn_mul ph pz3)
 let s2:=a*C4
 let s1:=a*(C3+B4)
 let s0:=a*(C2+B3+x4+c*y4+u*z4)
 have ps2:udn s2:=udn_mul pa pC4
 have ps1:udn s1:=udn_mul pa (udn_add pC3 pB4)
 have ps0:udn s0:=udn_mul pa (udn_add (udn_add (udn_add (udn_add pC2 pB3) px4) (udn_mul pc py4)) (udn_mul pu pz4))
 let A0:=a*(x0+c*y0+u*z0+B1*k+C2*t+B3*t+C3*(n*k))
 let A1:=a*(x1+c*y1+u*z1+B0+B1*j+C2*n+B3*n+C3*(n*j+t))
 let A2:=a*(x2+c*y2+u*z2+C0+B1+C2*m+B3*(m+k)+C3*n)
 let A3:=a*(x3+c*y3+u*z3+C1+B2+B3*j+C3*m)
 let Y0p:=a*Y0+c1*s0
 let Y1p:=a*Y1+c1*s1
 let Y2p:=a*Y2+c1*s2
 let Y3p:=a*Y3
 let z0p:=a*z0+c2*s0
 let z1p:=a*z1+c2*s1
 let z2p:=a*z2+c2*s2
 let z3p:=a*z3
 let X4p:=a*(x4+c*y4+u*z4)+(b*c1+G*c2)*s2
 have pA0:udn A0:=udn_mul pa (udn_add (udn_add (udn_add (udn_add (udn_add (udn_add px0 (udn_mul pc py0)) (udn_mul pu pz0)) (udn_mul pB1 pk)) (udn_mul pC2 pt)) (udn_mul pB3 pt)) (udn_mul pC3 (udn_mul pn pk)))
 have pA1:udn A1:=udn_mul pa (udn_add (udn_add (udn_add (udn_add (udn_add (udn_add (udn_add px1 (udn_mul pc py1)) (udn_mul pu pz1)) pB0) (udn_mul pB1 pj)) (udn_mul pC2 pn)) (udn_mul pB3 pn)) (udn_mul pC3 (udn_add (udn_mul pn pj) pt)))
 have pA2:udn A2:=udn_mul pa (udn_add (udn_add (udn_add (udn_add (udn_add (udn_add (udn_add px2 (udn_mul pc py2)) (udn_mul pu pz2)) pC0) pB1) (udn_mul pC2 pm)) (udn_mul pB3 (udn_add pm pk))) (udn_mul pC3 pn))
 have pA3:udn A3:=udn_mul pa (udn_add (udn_add (udn_add (udn_add (udn_add (udn_add px3 (udn_mul pc py3)) (udn_mul pu pz3)) pC1) pB2) (udn_mul pB3 pj)) (udn_mul pC3 pm))
 have pY0p:udn Y0p:=udn_add (udn_mul pa pY0) (udn_mul pc1 ps0)
 have pY1p:udn Y1p:=udn_add (udn_mul pa pY1) (udn_mul pc1 ps1)
 have pY2p:udn Y2p:=udn_add (udn_mul pa pY2) (udn_mul pc1 ps2)
 have pY3p:udn Y3p:=udn_mul pa pY3
 have pz0p:udn z0p:=udn_add (udn_mul pa pz0) (udn_mul pc2 ps0)
 have pz1p:udn z1p:=udn_add (udn_mul pa pz1) (udn_mul pc2 ps1)
 have pz2p:udn z2p:=udn_add (udn_mul pa pz2) (udn_mul pc2 ps2)
 have pz3p:udn z3p:=udn_mul pa pz3
 have pX4p:udn X4p:=udn_add (udn_mul pa (udn_add (udn_add px4 (udn_mul pc py4)) (udn_mul pu pz4)))
  (udn_mul (udn_add (udn_mul pb pc1) (udn_mul pG pc2)) ps2)
 have h2:(2:F[X])=0:=CharTwo.two_eq_zero
 have q:=grid62_35 en dl dt dv dw dn dq vn wn qn hv hw_lo hw_hi hw_ne hr_lo hr_hi hr_ne
  hdomW hdomV an detn da db dD dG ddet dh dahd
  pA0 pA1 pA2 pA3 pY0p pY1p pY2p pY3p pz0p pz1p pz2p pz3p pX4p pB4 pz4 (by
   rw [rw0,rv] at eq
   dsimp only [A0,A1,A2,A3,Y0p,Y1p,Y2p,Y3p,z0p,z1p,z2p,z3p,X4p,
    s0,s1,s2,B0,C0,B1,C1,B2,C2,B3,C3,B4,C4,Y0,Y1,Y2,Y3,D,G,det,Q0]
   have hcomb:a*((x0+x1*L+x2*T+x3*L*T+x4*N)*E ^ 2 +
    (y0+y1*L+y2*T+y3*L*T+y4*N)*(V+(a*L+b*T+c)*E)*E +
    (z0+z1*L+z2*T+z3*L*T+z4*N)*(W+h*(V*E)+(d*L+g*T+u)*E ^ 2)) -
    a*(B1+C3*n+B3*T)*E ^ 2*(L ^ 2-(T+j*L+k)) -
    a*(C2+B3+C3*L)*E ^ 2*(T ^ 2-(N+m*T+n*L+t))=0:=by
    rw [eq,ll,tt];ring
   dsimp only [B1,C2,B3,C3] at hcomb
   have heq:(a*(x0+c*y0+u*z0+(a*y1+d*z1)*k+(b*y2+g*z2)*t +
    (a*y3+d*z3)*t+(b*y3+g*z3)*(n*k))*E ^ 2 +
    a*(x1+c*y1+u*z1+(a*y0+d*z0)+(a*y1+d*z1)*j+(b*y2+g*z2)*n +
     (a*y3+d*z3)*n+(b*y3+g*z3)*(n*j+t))*(L*E ^ 2) +
    a*(x2+c*y2+u*z2+(b*y0+g*z0)+(a*y1+d*z1)+(b*y2+g*z2)*m +
     (a*y3+d*z3)*(m+k)+(b*y3+g*z3)*n)*(T*E ^ 2) +
    a*(x3+c*y3+u*z3+(b*y1+g*z1)+(a*y2+d*z2)+(a*y3+d*z3)*j +
     (b*y3+g*z3)*m)*(L*T*E ^ 2) +
    (a*(y0+h*z0)+c1*(a*(b*y2+g*z2+(a*y3+d*z3)+x4+c*y4+u*z4)))*(V*E) +
    (a*(y1+h*z1)+c1*(a*(b*y3+g*z3+(a*y4+d*z4))))*(L*(V*E)) +
    (a*(y2+h*z2)+c1*(a*(b*y4+g*z4)))*(T*(V*E)+b*(N*E ^ 2+c1*(V*E)+c2*W)) +
    a*(y3+h*z3)*(L*T*(V*E)+a*(N*E ^ 2+c1*(V*E)+c2*W)+b*L*(N*E ^ 2+c1*(V*E)+c2*W)) +
    (a*z0+c2*(a*(b*y2+g*z2+(a*y3+d*z3)+x4+c*y4+u*z4)))*W +
    (a*z1+c2*(a*(b*y3+g*z3+(a*y4+d*z4))))*(L*W) +
    (a*z2+c2*(a*(b*y4+g*z4)))*(T*W+(g+b*h)*(N*E ^ 2+c1*(V*E)+c2*W)) +
    a*z3*(L*T*W+(d+a*h)*(N*E ^ 2+c1*(V*E)+c2*W)+(g+b*h)*L*(N*E ^ 2+c1*(V*E)+c2*W)) +
    (a*(x4+c*y4+u*z4)+(b*c1+(g+b*h)*c2)*(a*(b*y4+g*z4)))*(N*E ^ 2+c1*(V*E)+c2*W) +
    (a*y4+d*z4)*(a*L*(N*E ^ 2+c1*(V*E)+c2*W)+b*T*(N*E ^ 2+c1*(V*E)+c2*W)+N*(V*E)) +
    z4*((a*g+b*d)*T*(N*E ^ 2+c1*(V*E)+c2*W)+a*N*W+(a*h+(d+a*h+a*h))*N*(V*E)))
    =a*((x0+x1*L+x2*T+x3*L*T+x4*N)*E ^ 2 +
     (y0+y1*L+y2*T+y3*L*T+y4*N)*(V+(a*L+b*T+c)*E)*E +
     (z0+z1*L+z2*T+z3*L*T+z4*N)*(W+h*(V*E)+(d*L+g*T+u)*E ^ 2)) -
    a*((a*y1+d*z1)+(b*y3+g*z3)*n+(a*y3+d*z3)*T)*E ^ 2*(L ^ 2-(T+j*L+k)) -
    a*((b*y2+g*z2)+(a*y3+d*z3)+(b*y3+g*z3)*L)*E ^ 2*(T ^ 2-(N+m*T+n*L+t)):=by
    linear_combination (E*L*V*a*b*c1*h*z3+E*L*V*a*b*c1*y3+E*L*V*a*c1*d*z4+E*L*V*a*c1*g*z3+E*L*V*a^2*c1*y4+E*N*V*a*h*z4+E*N*V*d*z4+E*T*V*a*b*c1*y4+E*T*V*a*c1*g*z4+E*T*V*b*c1*d*z4+E*V*a*b*c1*c2*g*h*z4+E*V*a*b*c1*c2*g*y4+E*V*a*b*c1*h*z2+E*V*a*b*c1*y2+E*V*a*b*c1^2*g*z4+E*V*a*b^2*c1*c2*h*y4+E*V*a*b^2*c1^2*y4+E*V*a*c*c1*y4+E*V*a*c1*c2*g^2*z4+E*V*a*c1*d*z3+E*V*a*c1*g*z2+E*V*a*c1*u*z4+E*V*a*c1*x4+E*V*a^2*c1*h*z3+E*V*a^2*c1*y3+E^2*L*N*a*b*h*z3+E^2*N*T*b*d*z4+E^2*N*a*b*c1*g*z4+E^2*N*a*b*c2*g*h*z4+E^2*N*a*b*c2*g*y4+E^2*N*a*b*h*z2+E^2*N*a*b^2*c1*y4+E^2*N*a*b^2*c2*h*y4+E^2*N*a*c2*g^2*z4+E^2*N*a^2*h*z3+L*W*a*b*c2*h*z3+L*W*a*b*c2*y3+L*W*a*c2*d*z4+L*W*a*c2*g*z3+L*W*a^2*c2*y4+T*W*a*b*c2*y4+T*W*a*c2*g*z4+T*W*b*c2*d*z4+W*a*b*c1*c2*g*z4+W*a*b*c2*h*z2+W*a*b*c2*y2+W*a*b*c2^2*g*h*z4+W*a*b*c2^2*g*y4+W*a*b^2*c1*c2*y4+W*a*b^2*c2^2*h*y4+W*a*c*c2*y4+W*a*c2*d*z3+W*a*c2*g*z2+W*a*c2*u*z4+W*a*c2*x4+W*a*c2^2*g^2*z4+W*a^2*c2*h*z3+W*a^2*c2*y3)*h2
   rw [heq];exact hcomb)
 obtain ⟨rA0,rA1,rA2,rA3,rY0p,rY1p,rY2p,rY3p,rz0p,rz1p,rz2p,rz3p,rX4p,rB4,rfl⟩:=q
 have hy4:y4=0:=(mul_eq_zero.mp (by simpa [B4] using rB4)).resolve_left an
 subst hy4
 have hx4:x4=0:=(mul_eq_zero.mp (by simpa [X4p,s2,C4] using rX4p)).resolve_left an
 subst hx4
 have hz3:z3=0:=(mul_eq_zero.mp (by simpa [z3p] using rz3p)).resolve_left an
 subst hz3
 have hy3:y3=0:=(mul_eq_zero.mp (by simpa [Y3p,Y3] using rY3p)).resolve_left an
 subst hy3
 have hz2:z2=0:=(mul_eq_zero.mp (by simpa [z2p,s2,C4] using rz2p)).resolve_left an
 subst hz2
 have hy2:y2=0:=(mul_eq_zero.mp (by simpa [Y2p,Y2,s2,C4] using rY2p)).resolve_left an
 subst hy2
 have hz1:z1=0:=(mul_eq_zero.mp (by simpa [z1p,s1,C3,B4] using rz1p)).resolve_left an
 subst hz1
 have hy1:y1=0:=(mul_eq_zero.mp (by simpa [Y1p,Y1,s1,C3,B4] using rY1p)).resolve_left an
 subst hy1
 have hz0:z0=0:=(mul_eq_zero.mp (by simpa [z0p,s0,C2,B3] using rz0p)).resolve_left an
 subst hz0
 have hy0:y0=0:=(mul_eq_zero.mp (by simpa [Y0p,Y0,s0,C2,B3] using rY0p)).resolve_left an
 subst hy0
 have hx0:x0=0:=(mul_eq_zero.mp (by simpa [A0,B1,C2,B3,C3] using rA0)).resolve_left an
 have hx1:x1=0:=(mul_eq_zero.mp (by simpa [A1,B0,B1,C2,B3,C3] using rA1)).resolve_left an
 have hx2:x2=0:=(mul_eq_zero.mp (by simpa [A2,C0,B1,C2,B3,C3] using rA2)).resolve_left an
 have hx3:x3=0:=(mul_eq_zero.mp (by simpa [A3,C1,B2,B3,C3] using rA3)).resolve_left an
 exact ⟨hx0,hx1,hx2,hx3,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem uBAw35 {E L T R V W N c1 c2 a b c d g h u j k m n t:F[X]} {v w r:ℕ}
 (en:E ≠ 0) (dl:L.natDegree=128) (dt:T.natDegree=64)
 (dv:V.natDegree+E.natDegree=v) (dw:W.natDegree=w)
 (dn:N.natDegree<=32)
 (dq:(N*E ^ 2+c1*(V*E)+c2*W).natDegree=r)
 (vn:V ≠ 0) (wn:W ≠ 0) (qn:N*E ^ 2+c1*(V*E)+c2*W ≠ 0)
 (hv:v=2*E.natDegree+32)
 (hw_lo:2*E.natDegree < w) (hw_hi:w < 2*E.natDegree+64) (hw_ne:w ≠ 2*E.natDegree+32)
 (hr_lo:2*E.natDegree < r) (hr_hi:r < 2*E.natDegree+32) (hr_ne:r ≠ w)
 (hdomW:N.natDegree+w < 64+r) (hdomV:N.natDegree+v < 64+r)
 (an:a ≠ 0) (detn:a*g+b*d ≠ 0)
 (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
 (dh:h.natDegree=0)
 (pa:udn a) (pb:udn b) (pj:udn j) (pk:udn k) (pm:udn m)
 (pn:udn n) (pc:udn c) (pd:udn d) (pg:udn g) (ph:udn h)
 (pu:udn u) (pt:udn t) (pc1:udn c1) (pc2:udn c2)
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L+t)
 (rv:R=V+(a*L+b*T+c)*E)
 (rw0:R ^ 2=W+h*(V*E)+(d*L+g*T+u)*E ^ 2)
 (x0 y0 z0 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4:F[X])
 (rel:x0 ^ 256*E ^ 2+y0 ^ 256*R*E+z0 ^ 256*R ^ 2 +
  x1 ^ 256*L*E ^ 2+y1 ^ 256*L*R*E+z1 ^ 256*L*R ^ 2 +
  x2 ^ 256*L ^ 2*E ^ 2+y2 ^ 256*L ^ 2*R*E+z2 ^ 256*L ^ 2*R ^ 2 +
  x3 ^ 256*L ^ 3*E ^ 2+y3 ^ 256*L ^ 3*R*E+z3 ^ 256*L ^ 3*R ^ 2 +
  x4 ^ 256*L ^ 4*E ^ 2+y4 ^ 256*L ^ 4*R*E+z4 ^ 256*L ^ 4*R ^ 2=0) :
 x0=0/\y0=0/\z0=0/\x1=0/\y1=0/\z1=0/\
 x2=0/\y2=0/\z2=0/\x3=0/\y3=0/\z3=0/\
 x4=0/\y4=0/\z4=0:=by
 have pw:=udn_pow (F:=F)
 have l3:L ^ 3=L*T+j*T+(j*j+k)*L+j*k:=by
  linear_combination (L+j)*ll
 have l4:L ^ 4=N+(m+j*j)*T+(n+j*j*j)*L+(t+j*j*k+k*k):=by
  have hsq:L ^ 4=T ^ 2+j ^ 2*L ^ 2+k ^ 2:=by
   have:(L ^ 2) ^ 2=(T+j*L+k) ^ 2:=congrArg (· ^ 2) ll
   rw [<- pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow] at this
   exact this
  rw [hsq,tt,ll];ring
 have pjj:udn (j*j):=udn_mul pj pj
 have pjjk:udn (j*j+k):=udn_add pjj pk
 have pjk:udn (j*k):=udn_mul pj pk
 have pmjj:udn (m+j*j):=udn_add pm pjj
 have pnjjj:udn (n+j*j*j):=udn_add pn (udn_mul pjj pj)
 have ptjk2:udn (t+j*j*k+k*k):=udn_add (udn_add pt (udn_mul pjj pk)) (udn_mul pk pk)
 have q:=tri62_35 en dl dt dv dw dn dq vn wn qn hv hw_lo hw_hi hw_ne hr_lo hr_hi hr_ne
  hdomW hdomV an detn da db dd dg dh
  pa pb pj pk pm pn pc pd pg ph pu pt pc1 pc2 ll tt rv rw0
  (udn_add (udn_add (udn_add (pw x0) (udn_mul pk (pw x2))) (udn_mul pjk (pw x3))) (udn_mul ptjk2 (pw x4)))
  (udn_add (udn_add (udn_add (pw x1) (udn_mul pj (pw x2))) (udn_mul pjjk (pw x3))) (udn_mul pnjjj (pw x4)))
  (udn_add (udn_add (pw x2) (udn_mul pj (pw x3))) (udn_mul pmjj (pw x4)))
  (pw x3) (pw x4)
  (udn_add (udn_add (udn_add (pw y0) (udn_mul pk (pw y2))) (udn_mul pjk (pw y3))) (udn_mul ptjk2 (pw y4)))
  (udn_add (udn_add (udn_add (pw y1) (udn_mul pj (pw y2))) (udn_mul pjjk (pw y3))) (udn_mul pnjjj (pw y4)))
  (udn_add (udn_add (pw y2) (udn_mul pj (pw y3))) (udn_mul pmjj (pw y4)))
  (pw y3) (pw y4)
  (udn_add (udn_add (udn_add (pw z0) (udn_mul pk (pw z2))) (udn_mul pjk (pw z3))) (udn_mul ptjk2 (pw z4)))
  (udn_add (udn_add (udn_add (pw z1) (udn_mul pj (pw z2))) (udn_mul pjjk (pw z3))) (udn_mul pnjjj (pw z4)))
  (udn_add (udn_add (pw z2) (udn_mul pj (pw z3))) (udn_mul pmjj (pw z4)))
  (pw z3) (pw z4) (by
   rw [l4,l3,ll] at rel
   linear_combination rel)
 obtain ⟨hx0,hx1,hx2,hx3,hx4,hy0,hy1,hy2,hy3,hy4,hz0,hz1,hz2,hz3,hz4⟩:=q
 simp only [hx4,hy4,hz4,hx3,hy3,hz3,mul_zero,add_zero] at hx2 hy2 hz2 hx1 hy1 hz1 hx0 hy0 hz0
 simp only [hx2,hy2,hz2,mul_zero,add_zero] at hx1 hy1 hz1 hx0 hy0 hz0
 exact ⟨eq_zero_of_pow_eq_zero hx0,eq_zero_of_pow_eq_zero hy0,eq_zero_of_pow_eq_zero hz0,
  eq_zero_of_pow_eq_zero hx1,eq_zero_of_pow_eq_zero hy1,eq_zero_of_pow_eq_zero hz1,
  eq_zero_of_pow_eq_zero hx2,eq_zero_of_pow_eq_zero hy2,eq_zero_of_pow_eq_zero hz2,
  eq_zero_of_pow_eq_zero hx3,eq_zero_of_pow_eq_zero hy3,eq_zero_of_pow_eq_zero hz3,
  eq_zero_of_pow_eq_zero hx4,eq_zero_of_pow_eq_zero hy4,eq_zero_of_pow_eq_zero hz4⟩
private theorem u34_35 [IsAlgClosed F] (z:F):udn (C z):=by
 obtain ⟨q,e⟩:=IsAlgClosed.exists_pow_nat_eq z (n:=256) (by decide)
 exact ⟨C q,by rw [<- map_pow,e]⟩
theorem uAz7_76_35 [IsAlgClosed F] (η : BF64 →+* F) {e p:F[X]} (en:e ≠ 0)
 (hi:p.natDegree < e.natDegree+32)
 (bad4:p.natDegree ≠ e.natDegree+4)
 (bad8:p.natDegree ≠ e.natDegree+8)
 (bad16:p.natDegree ≠ e.natDegree+16) :
 Independent35 e (e*linear η high6+p) (linear η low6):=by
 intro a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3 a4 b4 c4 rel
 obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,
  dt,dv0,dw0,dn,an,bn,_,da,db,dd,dg,dh,
  pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
  ll,tt,rr,ss,_,hV0,hW0,hN,ha,hb,_,_,_,_,_,hd,hg,hh,_,_⟩:=uASq η
 set L:=linear η low6 with hL_eq
 set R:=e*linear η high6+p with hR_eq
 have dl:L.natDegree=128:=udv η low6 7 ujt.1 ujt.2
 set V:=e*V₀ + p with hV_eq
 set W:=e ^ 2*W₀ + p ^ 2-h*p*e with hW_eq
 have dv:V.natDegree=e.natDegree+32:=by
  have j0:=natDegree_mul en (ndne dv0 (by decide))
  rw [hV_eq,natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
 let w:=max 16 (2*p.natDegree-2*e.natDegree)
 have dw:W.natDegree=2*e.natDegree+w:=by
  have j0:=natDegree_mul (pow_ne_zero 2 en) (ndne dw0 (by decide))
  rw [natDegree_pow] at j0
  have d0:=natDegree_pow p 2
  have low:=(natDegree_mul_le (p:=h*p) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
  have x:(e ^ 2*W₀ + p ^ 2).natDegree=2*e.natDegree+w:=by
   unfold w
   by_cases hlt:p.natDegree < e.natDegree+8
   ·rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
   ·rw [natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
  rw [hW_eq];unfold w at *
  rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
 have vn:=ndne dv (by omega)
 have wn:=ndne dw (by unfold w;omega)
 have rv:R=V+(a*L+b*T+c)*e:=by
  rw [hR_eq,hV_eq,hL_eq];rw [rr];ring
 have rw0:R ^ 2=W+h*(V*e)+(d*L+g*T+u)*e ^ 2:=by
  rw [hR_eq,hW_eq,hV_eq,hL_eq];rw [add_pow_char _ _ 2,mul_pow,ss];ring
 let σ : BF64 →+* F[X]:=C.comp η
 have detn:a*g+b*d ≠ 0:=by
  rw [ha,hg,hb,hd]
  change σ coa62 * σ cog62 + σ cob62 * σ cod62 ≠ 0
  rw [<- map_mul,<- map_mul,<- map_add]
  exact C_ne_zero.mpr ((map_ne_zero η).mpr det62_ne)
 let α1:F[X]:=C (η coc1_62)
 let α2:F[X]:=C (η coc2_62)
 have hα1_udn:udn α1:=u34_35 (η coc1_62)
 have hα2_udn:udn α2:=u34_35 (η coc2_62)
 have h0_udn:udn (0:F[X]):=⟨0,by simp⟩
 let N0p:=linear η coN0p62
 have dN0p:N0p.natDegree=8:=udv η coN0p62 3 (by decide) (by decide +kernel)
 have hNrel:N=α1*V₀ + α2*W₀ + N0p:=by
  rw [hN,hV0,hW0]
  change ucw.leval σ coN62 Polynomial.X=_
  rw [rowN0p62,ucw.lplus,ucw.lplus,ucw.lscale,ucw.lscale]
  rfl
 have dα1 : α1.natDegree=0:=natDegree_C _
 have dα2 : α2.natDegree=0:=natDegree_C _
 have α2n : α2 ≠ 0:=C_ne_zero.mpr ((map_ne_zero η).mpr coc2_ne)
 have α1n : α1 ≠ 0:=C_ne_zero.mpr ((map_ne_zero η).mpr coc1_ne)
 have dα12:(α1 + α2*h).natDegree=0:=Nat.eq_zero_of_le_zero
  ((natDegree_add_le _ _).trans (max_le dα1.le (natDegree_mul_le.trans (by omega))))
 clear hL_eq hR_eq hV0 hW0 hN ha hb hd hg hh
 clear_value L R
 by_cases hlt8:p.natDegree < e.natDegree+8
 · -- Regime 1: gap < 8 (gap ≠ 4), use Q0 = N*e^2 + α1*(V*e) + α2*W = e^2*N0p + α2*p^2 + (α1 + α2*h)*p*e
   have hQeq:N*e ^ 2 + α1*(V*e) + α2*W=e ^ 2*N0p + α2*p ^ 2+(α1 + α2*h)*p*e:=by
    rw [hNrel,hV_eq,hW_eq]
    have h2:(2:F[X])=0:=CharTwo.two_eq_zero
    linear_combination (α1*e ^ 2*V₀ + α2*e ^ 2*W₀ - α2*e*h*p)*h2
   clear hV_eq hW_eq
   clear_value V W
   let q0:=max 8 (2*p.natDegree-2*e.natDegree)
   have dq:(N*e ^ 2 + α1*(V*e) + α2*W).natDegree=2*e.natDegree+q0:=by
    rw [hQeq]
    have dA:(e ^ 2*N0p).natDegree=2*e.natDegree+8:=by
     rw [natDegree_mul (pow_ne_zero 2 en) (ndne dN0p (by decide)),natDegree_pow,dN0p]
    have dB:(α2*p ^ 2).natDegree=2*p.natDegree:=by
     by_cases hp0:p=0
     ·simp [hp0]
     ·rw [natDegree_mul α2n (pow_ne_zero 2 hp0),dα2,natDegree_pow,zero_add]
    have dC:((α1 + α2*h)*p*e).natDegree<=p.natDegree+e.natDegree:=
     natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
    have dAB:(e ^ 2*N0p + α2*p ^ 2).natDegree=2*e.natDegree+q0:=by
     unfold q0
     by_cases hlt4:p.natDegree < e.natDegree+4
     ·rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
     ·rw [natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
    rw [natDegree_add_eq_left_of_natDegree_lt (by unfold q0 at *;omega)]
    exact dAB
   have qn:=ndne dq (by unfold q0;omega)
   exact uBAw35 en dl dt (V:=V) (W:=W) (c1:=α1) (c2:=α2)
    (v:=2*e.natDegree+32) (w:=2*e.natDegree+w) (r:=2*e.natDegree+q0)
    (by omega) dw dn dq vn wn qn
    rfl (by unfold w;omega) (by unfold w;omega) (by unfold w;omega)
    (by unfold q0;omega) (by unfold q0;omega) (by unfold w q0;omega)
    (by unfold w q0;omega) (by unfold q0;omega)
    an detn da db dd dg dh
    pa pb pj pk pm pn pc pd pg ph pu pt hα1_udn hα2_udn
    ll tt rv rw0 a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3 a4 b4 c4 rel
 · -- Regime 2: 8 < gap < 32 (gap ≠ 16), use Q0' = N*e^2 + α1*(V*e) + 0*W = e^2*(α2*W0 + N0p) + α1*p*e
   have hQeq:N*e ^ 2 + α1*(V*e)+0*W=e ^ 2*(α2*W₀ + N0p) + α1*p*e:=by
    rw [hNrel,hV_eq]
    have h2:(2:F[X])=0:=CharTwo.two_eq_zero
    linear_combination (α1*e ^ 2*V₀)*h2
   clear hV_eq hW_eq
   clear_value V W
   let q0:=max 16 (p.natDegree-e.natDegree)
   have dq:(N*e ^ 2 + α1*(V*e)+0*W).natDegree=2*e.natDegree+q0:=by
    rw [hQeq]
    have dW0c:(α2*W₀).natDegree=16:=by
     rw [natDegree_mul α2n (ndne dw0 (by decide)),dα2,dw0,zero_add]
    have dW0N:(α2*W₀ + N0p).natDegree=16:=
     (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans dW0c
    have dA:(e ^ 2*(α2*W₀ + N0p)).natDegree=2*e.natDegree+16:=by
     rw [natDegree_mul (pow_ne_zero 2 en) (ndne dW0N (by decide)),natDegree_pow,dW0N]
    have hp0:p ≠ 0:=by
     intro z;rw [z,natDegree_zero] at hlt8;omega
    have dB:(α1*p*e).natDegree=p.natDegree+e.natDegree:=by
     rw [natDegree_mul (mul_ne_zero α1n hp0) en,natDegree_mul α1n hp0,dα1,zero_add]
    unfold q0
    by_cases hlt16:p.natDegree < e.natDegree+16
    ·rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
    ·rw [natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
   have qn:=ndne dq (by unfold q0;omega)
   exact uBAw35 en dl dt (V:=V) (W:=W) (c1:=α1) (c2:=0)
    (v:=2*e.natDegree+32) (w:=2*e.natDegree+w) (r:=2*e.natDegree+q0)
    (by omega) dw dn dq vn wn qn
    rfl (by unfold w;omega) (by unfold w;omega) (by unfold w;omega)
    (by unfold q0;omega) (by unfold q0;omega) (by unfold w q0;omega)
    (by unfold w q0;omega) (by unfold q0;omega)
    an detn da db dd dg dh
    pa pb pj pk pm pn pc pd pg ph pu pt hα1_udn h0_udn
    ll tt rv rw0 a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3 a4 b4 c4 rel
/-!
## Part 3: Closing `gap = 4` (`uAuI76_35_gap4`), `gap = 32` without `cap16` (`uDih76_34_nohi`),
`e = 0, p = 64` (`uGap64_34_z0`), and unified `uBPV76_64_35`!
-/
private def c2_62_inv:BF64:=elt 18247582884915263106
private def h_eff_62:BF64:=coh62+coc1_62*c2_62_inv
private def coN0p62_sc:List BF64:=ucw.scale c2_62_inv coN0p62
private theorem c2_62_mul_inv:c2_62_inv*coc2_62=1:=by decide +kernel
private theorem h_eff_62_mul:coc2_62*h_eff_62=coc2_62*coh62+coc1_62:=by decide +kernel
private def uAVr3 {K:Type} [Field K] (h w0 w1 w2 w3:K):K:=
 ((w0 ^ 2+h ^ 2*w1) ^ 2+h ^ 6*w2) ^ 2+h ^ 14*w3
private theorem uAVr3_ne :
 uAVr3 h_eff_62 (atIndex coN0p62_sc 0) (atIndex coN0p62_sc 1)
  (atIndex coN0p62_sc 2) (atIndex coN0p62_sc 3) ≠ 0:=by decide +kernel
private theorem uD0y3 (h x0 x1 x2:F) :
 uAVr3 h (h*x0) (x0 ^ 2+h*x1) (x1 ^ 2+h*x2) (x2 ^ 2)=0:=by
 unfold uAVr3
 have h1:(h*x0) ^ 2+h ^ 2*(x0 ^ 2+h*x1)=h ^ 3*x1:=by
  rw [mul_pow,mul_add,<- add_assoc,CharTwo.add_self_eq_zero];ring
 have h2:(h ^ 3*x1) ^ 2+h ^ 6*(x1 ^ 2+h*x2)=h ^ 7*x2:=by
  rw [mul_pow,<- pow_mul,show 3*2=6 by decide,mul_add,<- add_assoc,CharTwo.add_self_eq_zero];ring
 rw [h1,h2,mul_pow,<- pow_mul,show 7*2=14 by decide,CharTwo.add_self_eq_zero]
private theorem linear_scale_eq (η : BF64 →+* F) (a:BF64) (xs:List BF64) :
 linear η (ucw.scale a xs)=C (η a)*linear η xs:=by
 unfold linear
 exact lscale (ι:=C.comp η) a xs X
private theorem uCb4_gap4 (η : BF64 →+* F) (A:F[X]) (da:A.natDegree<=4) :
 0 < (linear η coN0p62_sc+A ^ 2-C (η h_eff_62)*A).natDegree:=by
 by_contra! lo
 have step (n:ℕ) : η (atIndex coN0p62_sc n)=(A ^ 2).coeff (2 ^ n) + η h_eff_62*A.coeff (2 ^ n):=by
  have hi:=coeff_eq_zero_of_natDegree_lt (lo.trans_lt (show 0 < 2 ^ n by positivity))
  rw [coeff_sub,coeff_add,uek,coeff_C_mul] at hi
  rw [sub_eq_add_neg,CharTwo.neg_eq,add_assoc] at hi
  exact (eq_neg_of_add_eq_zero_left hi).trans (CharTwo.neg_eq _)
 have s0 : η (atIndex coN0p62_sc 0)=η h_eff_62*A.coeff 1:=by
  have h:=step 0;rw [pow_zero,uAry] at h;simpa using h
 have s1 : η (atIndex coN0p62_sc 1)=(A.coeff 1) ^ 2 + η h_eff_62*A.coeff 2:=by
  have h:=step 1;rw [pow_one,uAry] at h;simpa using h
 have s2 : η (atIndex coN0p62_sc 2)=(A.coeff 2) ^ 2 + η h_eff_62*A.coeff 4:=by
  have h:=step 2;rw [show (2:ℕ) ^ 2=4 by decide,uAry] at h;simpa using h
 have s3 : η (atIndex coN0p62_sc 3)=(A.coeff 4) ^ 2:=by
  have h:=step 3
  have hA8:A.coeff 8=0:=coeff_eq_zero_of_natDegree_lt (by omega)
  rw [show (2:ℕ) ^ 3=8 by decide,hA8,uAry] at h
  simpa using h
 have hv : η (uAVr3 h_eff_62 (atIndex coN0p62_sc 0) (atIndex coN0p62_sc 1)
  (atIndex coN0p62_sc 2) (atIndex coN0p62_sc 3))=0:=by
  simp only [uAVr3,map_add,map_mul,map_pow,s0,s1,s2,s3]
  exact uD0y3 (η h_eff_62) (A.coeff 1) (A.coeff 2) (A.coeff 4)
 exact (map_ne_zero η).mpr uAVr3_ne hv
theorem uAuI76_35_gap4 [IsAlgClosed F] (η : BF64 →+* F) {e p:F[X]} (en:e ≠ 0)
 (he:0 < e.natDegree) (gap:p.natDegree=e.natDegree+4) :
 Independent35 e (e*linear η high6+p) (linear η low6):=by
 intro a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3 a4 b4 c4 rel
 obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,
  dt,dv0,dw0,dn,an,bn,_,da,db,dd,dg,dh,
  pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
  ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=uASq η
 let L:=linear η low6;let R:=e*linear η high6+p
 have dl:L.natDegree=128:=udv η low6 7 ujt.1 ujt.2
 let σ : BF64 →+* F[X]:=C.comp η
 have detn:a*g+b*d ≠ 0:=by
  rw [ea,eg,eb,ed]
  change σ coa62 * σ cog62 + σ cob62 * σ cod62 ≠ 0
  rw [<- map_mul,<- map_mul,<- map_add]
  exact C_ne_zero.mpr ((map_ne_zero η).mpr det62_ne)
 let V:=e*V₀ + p
 let W:=e ^ 2*W₀ + p ^ 2-h*p*e
 have dv:V.natDegree=e.natDegree+32:=by
  have j0:=natDegree_mul en (ndne dv0 (by decide))
  unfold V;rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
 have dw:W.natDegree=2*e.natDegree+16:=by
  have j0:=natDegree_mul (pow_ne_zero 2 en) (ndne dw0 (by decide))
  rw [natDegree_pow] at j0
  have d0:=natDegree_pow p 2
  have low:=(natDegree_mul_le (p:=h*p) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
  have x:(e ^ 2*W₀ + p ^ 2).natDegree=2*e.natDegree+16:=by
   rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
  unfold W;rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
 have vn:=ndne dv (by omega)
 have wn:=ndne dw (by omega)
 have rv:R=V+(a*L+b*T+c)*e:=by unfold R V L;rw [rr];ring
 have rw0:R ^ 2=W+h*(V*e)+(d*L+g*T+u)*e ^ 2:=by
  unfold R W V L;rw [add_pow_char _ _ 2,mul_pow,ss];ring
 let α1:F[X]:=C (η coc1_62)
 let α2:F[X]:=C (η coc2_62)
 let N0p:F[X]:=linear η coN0p62
 have hα1_udn:udn α1:=u34_35 (η coc1_62)
 have hα2_udn:udn α2:=u34_35 (η coc2_62)
 have α2n : α2 ≠ 0:=C_ne_zero.mpr ((map_ne_zero η).mpr coc2_ne)
 have dα1 : α1.natDegree=0:=natDegree_C _
 have dα2 : α2.natDegree=0:=natDegree_C _
 have dN0p:N0p.natDegree=8:=udv η coN0p62 3 (by decide) (by decide +kernel)
 have hNrel:N=α1*V₀ + α2*W₀ + N0p:=by
  rw [eN,eV,eW]
  change ucw.leval σ coN62 Polynomial.X=_
  rw [rowN0p62,ucw.lplus,ucw.lplus,ucw.lscale,ucw.lscale]
  rfl
 have hQeq:N*e ^ 2 + α1*(V*e) + α2*W=
  e ^ 2*N0p + α2*p ^ 2 - α2*h*p*e + α1*p*e:=by
  rw [hNrel];unfold V W
  have h2:(2:F[X])=0:=CharTwo.two_eq_zero
  linear_combination (α1*e ^ 2*V₀ + α2*e ^ 2*W₀)*h2
 obtain ⟨A,Rem,hRem,hp_eq⟩:=uASy e p he
 have dA:A.natDegree<=4:=by
  by_cases hAz:A=0
  ·rw [hAz,natDegree_zero];omega
  ·have dm:=natDegree_mul hAz en
   have hpe:p.natDegree=(A*e).natDegree:=by
    rw [<- hp_eq,mul_comm e A,natDegree_add_eq_right_of_natDegree_lt (by omega)]
   omega
 have hQ_hi:(N*e ^ 2 + α1*(V*e) + α2*W).natDegree<=2*e.natDegree+8:=by
  rw [hQeq]
  have d1:(e ^ 2*N0p).natDegree<=2*e.natDegree+8:=
   natDegree_mul_le.trans (by rw [natDegree_pow,dN0p])
  have d2:(α2*p ^ 2).natDegree<=2*e.natDegree+8:=
   natDegree_mul_le.trans (by rw [dα2,natDegree_pow,gap];omega)
  have d3:(α2*h*p*e).natDegree<=2*e.natDegree+8:=by
   have h1:(α2*h).natDegree<=0:=natDegree_mul_le.trans (by omega)
   have h2:(α2*h*p).natDegree<=e.natDegree+4:=natDegree_mul_le.trans (by omega)
   exact natDegree_mul_le.trans (by omega)
  have d4:(α1*p*e).natDegree<=2*e.natDegree+8:=by
   have h1:(α1*p).natDegree<=e.natDegree+4:=natDegree_mul_le.trans (by omega)
   exact natDegree_mul_le.trans (by omega)
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
   (max_le ((natDegree_add_le _ _).trans (max_le d1 d2)) d3)) d4)
 let P_sc:=linear η coN0p62_sc+A ^ 2-C (η h_eff_62)*A
 have hPpos:0 < P_sc.natDegree:=uCb4_gap4 η A dA
 have hPne:P_sc ≠ 0:=by intro z;rw [z,natDegree_zero] at hPpos;omega
 have hsplit:N*e ^ 2 + α1*(V*e) + α2*W=
  α2*e ^ 2*P_sc+(α2*Rem ^ 2 - α2*C (η h_eff_62)*Rem*e):=by
  rw [hQeq,<- hp_eq,add_pow_char _ _ 2,eh]
  have hNsc : α2*linear η coN0p62_sc=N0p:=by
   unfold α2 N0p coN0p62_sc
   rw [linear_scale_eq,<- mul_assoc,<- map_mul,<- map_mul,mul_comm coc2_62 c2_62_inv,
    c2_62_mul_inv,map_one,map_one,one_mul]
  have hheff : α2*C (η h_eff_62)=α2*C (η coh62) + α1:=by
   unfold α1 α2
   rw [<- map_mul,<- map_mul,h_eff_62_mul,map_add,map_mul,map_add,map_mul]
  have h2:(2:F[X])=0:=CharTwo.two_eq_zero
  dsimp only [P_sc]
  simp only [CharTwo.sub_eq_add]
  have step1:e ^ 2*N0p + α2*(Rem ^ 2+(e*A) ^ 2) + α2*C (η coh62)*(Rem+e*A)*e +
   α1*(Rem+e*A)*e=
   e ^ 2*(α2*linear η coN0p62_sc) + α2*(Rem ^ 2+(e*A) ^ 2) +
   (α2*C (η h_eff_62))*(Rem+e*A)*e:=by
   rw [hNsc,hheff];ring
  rw [step1];ring_nf
 have dMain:(α2*e ^ 2*P_sc).natDegree=2*e.natDegree+P_sc.natDegree:=by
  rw [natDegree_mul (mul_ne_zero α2n (pow_ne_zero 2 en)) hPne,
   natDegree_mul α2n (pow_ne_zero 2 en),dα2,natDegree_pow,zero_add]
 have dTail:(α2*Rem ^ 2 - α2*C (η h_eff_62)*Rem*e).natDegree < 2*e.natDegree:=by
  have d1:(α2*Rem ^ 2).natDegree < 2*e.natDegree:=by
   refine (natDegree_mul_le).trans_lt ?_
   rw [dα2,natDegree_pow];omega
  have d2:(α2*C (η h_eff_62)*Rem*e).natDegree < 2*e.natDegree:=by
   have d0:(α2*C (η h_eff_62)).natDegree=0:=by
    unfold α2;rw [<- map_mul];exact natDegree_C _
   exact (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (by rw [d0])) le_rfl)).trans_lt (by omega)
  exact (natDegree_sub_le _ _).trans_lt (max_lt d1 d2)
 have hQ_lo:2*e.natDegree < (N*e ^ 2 + α1*(V*e) + α2*W).natDegree:=by
  rw [hsplit,natDegree_add_eq_left_of_natDegree_lt (by omega),dMain];omega
 have qn:N*e ^ 2 + α1*(V*e) + α2*W ≠ 0:=by
  intro z;rw [z,natDegree_zero] at hQ_lo;omega
 exact uBAw35 en dl dt (V:=V) (W:=W) (c1:=α1) (c2:=α2)
  (v:=2*e.natDegree+32) (w:=2*e.natDegree+16)
  (r:=(N*e ^ 2 + α1*(V*e) + α2*W).natDegree)
  (by omega) dw dn rfl vn wn qn
  rfl (by omega) (by omega) (by omega)
  hQ_lo (by omega) (by omega)
  (by omega) (by omega)
  an detn da db dd dg dh
  pa pb pj pk pm pn pc pd pg ph pu pt hα1_udn hα2_udn
  ll tt rv rw0 a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3 a4 b4 c4 rel
/-!
## Part 4: TRUE no-`hi` `uDih76_34_nohi` (works for ALL `e.natDegree > 0`, ZERO `e ≤ 31` cap!)
-/
private theorem coeff_sq_even_64 (A:F[X]) (m:ℕ):(A ^ 2).coeff (2*m)=(A.coeff m) ^ 2:=by
 induction A using Polynomial.induction_on' with
 | add p q hp hq => rw [add_pow_char _ _ 2,coeff_add,coeff_add,add_pow_char _ _ 2,hp,hq]
 | monomial n c =>
  rw [pow_two,monomial_mul_monomial,coeff_monomial,coeff_monomial]
  by_cases h:n=m
  ·subst h;simp [show n+n=2*n by omega,pow_two]
  ·simp [show n+n ≠ 2*m by omega,h]
private theorem coeff_sq_odd_64 (A:F[X]) (m:ℕ):(A ^ 2).coeff (2*m+1)=0:=by
 induction A using Polynomial.induction_on' with
 | add p q hp hq => rw [add_pow_char _ _ 2,coeff_add,hp,hq,add_zero]
 | monomial n c =>
  rw [pow_two,monomial_mul_monomial,coeff_monomial]
  simp [show n+n ≠ 2*m+1 by omega]
private theorem linear_coeff_not_pow2_64 (η : BF64 →+* F) (xs:List BF64) (m:ℕ) (hm : ∀ k,m ≠ 2 ^ k) :
 (linear η xs).coeff m=0:=by
 have h : ∀ (l:List BF64) (k:ℕ),(ucw.leval (C.comp η) l (X ^ (2 ^ k))).coeff m=0:=by
  intro l;induction l with
  | nil => intro k;simp [ucw.leval]
  | cons a tl ih =>
   intro k
   simp only [ucw.leval,RingHom.comp_apply,coeff_add,coeff_C_mul_X_pow,<- pow_mul,
    show 2 ^ k*2=2 ^ (k+1) by ring]
   rw [if_neg (hm k),zero_add,ih (k+1)]
 simpa [linear] using h xs 0
private theorem addPoly_of_pow2_deg (q:F[X]) (B:ℕ) (dq:q.natDegree<=2 ^ B)
 (h0:q.coeff 0=0) (hm : ∀ m,1 ≤ m->(∀ k,m ≠ 2 ^ k)->q.coeff m=0) :
 AddPoly q:=by
 have hcoeff_sum : ∀ (s:Finset ℕ) (f:ℕ->F[X]) (n:ℕ),
  (∑ k ∈ s,f k).coeff n=∑ k ∈ s,(f k).coeff n:=by
  intro s f n
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons,coeff_add,ih]
 have heval_sum : ∀ (R:Type) [CommRing R] (σ : F →+* R) (z:R) (s:Finset ℕ) (f:ℕ->F[X]),
  (∑ k ∈ s,f k).eval₂ σ z=∑ k ∈ s,(f k).eval₂ σ z:=by
  intro R _ σ z s f
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons,eval₂_add,Finset.sum_cons,ih]
 have hq_eq:q=∑ k ∈ Finset.range (B+1),C (q.coeff (2 ^ k))*Polynomial.X ^ (2 ^ k):=by
  ext n
  rw [hcoeff_sum]
  simp only [coeff_C_mul_X_pow]
  by_cases hn0:n=0
  ·subst hn0;rw [h0,Finset.sum_eq_zero]
   intro k _;rw [if_neg (by positivity)]
  ·by_cases hgt:2 ^ B < n
   ·rw [coeff_eq_zero_of_natDegree_lt (by omega),Finset.sum_eq_zero]
    intro k hk;rw [Finset.mem_range] at hk
    have hle:2 ^ k<=2 ^ B:=Nat.pow_le_pow_right (by decide:0 < 2) (by omega)
    rw [if_neg (by omega)]
   ·by_cases hpow : ∃ k < B+1,n=2 ^ k
    ·obtain ⟨k,hk,rfl⟩:=hpow
     rw [Finset.sum_eq_single k]
     ·simp
     ·intro j _ hjk
      have hne:2 ^ k ≠ 2 ^ j:=fun h => hjk (Nat.pow_right_injective (by decide:2<=2) h).symm
      rw [if_neg hne]
     ·intro h;exact absurd (Finset.mem_range.mpr hk) h
    ·have hall : ∀ k,n ≠ 2 ^ k:=by
      intro k heq
      by_cases hkB:k < B+1
      ·exact hpow ⟨k,hkB,heq⟩
      ·have:2 ^ (B+1)<=2 ^ k:=Nat.pow_le_pow_right (by decide:0 < 2) (by omega)
       rw [pow_succ] at this;omega
     rw [hm n (by omega) hall,Finset.sum_eq_zero]
     intro k _;rw [if_neg (hall k)]
 rw [hq_eq]
 intro R _ _ σ x y
 rcases subsingleton_or_nontrivial R with _ | _
 ·exact Subsingleton.elim _ _
 haveI:CharP R 2:=charP_of_injective_ringHom σ.injective 2
 rw [heval_sum R σ (x+y),heval_sum R σ x,heval_sum R σ y,<- Finset.sum_add_distrib]
 apply Finset.sum_congr rfl;intro k _
 simp only [eval₂_mul,eval₂_C,eval₂_X_pow]
 rw [add_pow_char_pow _ _ 2,mul_add]
private def Free_loc (p q r s u v w z:F[X]):Prop:=
 ∀ ⦃a b c d e f g h:F[X]⦄,
  udn a->udn b->udn c->udn d->udn e->udn f->udn g->udn h->
  a*p+b*q+c*r+d*s+e*u+f*v+g*w+h*z=0->
  a=0/\b=0/\c=0/\d=0/\e=0/\f=0/\g=0/\h=0
private theorem baseFree_loc {p q r s u v w z:F[X]} {k t:ℕ}
 (pn:p ≠ 0) (dp:p.natDegree=k) (dq:q.natDegree=k+128)
 (dr:r.natDegree=k+64) (ds:s.natDegree=k+t)
 (du:u.natDegree=k+192) (dv:v.natDegree=k+128+t)
 (dw:w.natDegree=k+64+t) (dz:z.natDegree=k+192+t)
 (tp:0 < t) (tl:t < 64):Free_loc p q r s u v w z:=by
 intro a b c d e f g h pa pb pc pd pe pf pg ph he
 obtain ⟨a,rfl⟩:=pa;obtain ⟨b,rfl⟩:=pb;obtain ⟨c,rfl⟩:=pc;obtain ⟨d,rfl⟩:=pd
 obtain ⟨e,rfl⟩:=pe;obtain ⟨f,rfl⟩:=pf;obtain ⟨g,rfl⟩:=pg;obtain ⟨h,rfl⟩:=ph
 let m:=if t=1 then 2 else 1
 have mm:m ≠ t/\0 < m/\m < 64:=by unfold m;split <;> omega
 have nz {A:F[X]} {n:ℕ} (bd:A.natDegree=n) (pos:0 < n):A ≠ 0:=by
  intro x;rw [x,natDegree_zero] at bd;omega
 have sep:Function.Injective (fun j:Fin 9 =>
  ![p.natDegree,q.natDegree,r.natDegree,s.natDegree,u.natDegree,v.natDegree,w.natDegree,z.natDegree,
   ((Polynomial.X:F[X]) ^ (k+m)).natDegree] j % 256):=by
  rw [dp,dq,dr,ds,du,dv,dw,dz,natDegree_X_pow]
  let T:Fin 9->ℕ:=![0,128,64,t,192,128+t,64+t,192+t,m]
  have ih:Function.Injective T:=by intro x y;fin_cases x <;> fin_cases y <;> simp [T] <;> omega
  have bd (x:Fin 9):T x < 256:=by fin_cases x <;> simp [T] <;> omega
  have eq : ![k,k+128,k+64,k+t,k+192,k+128+t,k+64+t,k+192+t,k+m]=
   fun j => k+T j:=by funext j;fin_cases j <;> simp [T,add_assoc]
  intro i j h;rw [eq] at h
  change (k+T i) % 256=(k+T j) % 256 at h
  have:=bd i;have:=bd j;apply ih;omega
 obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,_⟩:=
  indep9 a b c d e f g h 0 p q r s u v w z _
   ⟨pn,nz dq (by omega),nz dr (by omega),nz ds (by omega),nz du (by omega),
    nz dv (by omega),nz dw (by omega),nz dz (by omega),pow_ne_zero _ X_ne_zero⟩
   sep (by simp [he])
 simp
private theorem gram31_loc {A M E L T a D j:F[X]} {v:ℕ} (en:E ≠ 0)
 (dl:L.natDegree=128) (dt:T.natDegree=64)
 (dA:A.natDegree=E.natDegree+64) (dM:M.natDegree=2*E.natDegree+v)
 (da:a.natDegree=0) (dD:D.natDegree=0) (dj:j.natDegree=0)
 (vp:0 < v) (vl:v < 64) :
 Free_loc (E ^ 3) (L*E ^ 3) (A*E ^ 2) (M*E)
  (L*A*E ^ 2+a*T*E ^ 3) (L*M*E+D*T*E ^ 3) (A*M-a*D*T*E ^ 3)
  (L*(A*M)+a*T*M*E+D*T*A*E ^ 2+a*D*L*T*E ^ 3-a*D*j*T*E ^ 3):=by
 have nz {B:F[X]} {n:ℕ} (bd:B.natDegree=n) (pos:0 < n):B ≠ 0:=by
  intro x;rw [x,natDegree_zero] at bd;omega
 have ln:=nz dl (by decide);have an:=nz dA (by omega);have mn:=nz dM (by omega)
 have e2:=pow_ne_zero 2 en;have e3:=pow_ne_zero 3 en
 have f2:=natDegree_pow E 2;have f3:=natDegree_pow E 3
 have am:=natDegree_mul an mn;have amn:=mul_ne_zero an mn
 have r1:=natDegree_mul ln e3;have r2:=natDegree_mul an e2;have r3:=natDegree_mul mn en
 have r4:=natDegree_mul (mul_ne_zero ln an) e2;have r5:=natDegree_mul (mul_ne_zero ln mn) en
 have r7:=natDegree_mul ln amn
 rw [natDegree_mul ln an] at r4;rw [natDegree_mul ln mn] at r5
 have cost {u x:F[X]} {n m:ℕ} (hu:u.natDegree<=n) (hx:x.natDegree<=m) :
  (u*x).natDegree<=n+m:=natDegree_mul_le.trans (Nat.add_le_add hu hx)
 have t4:=cost (cost da.le dt.le) f3.le
 have t5:=cost (cost dD.le dt.le) f3.le
 have t6:=cost (cost (cost da.le dD.le) dt.le) f3.le
 have t71:=cost (cost (cost da.le dt.le) dM.le) (le_refl E.natDegree)
 have t72:=cost (cost (cost dD.le dt.le) dA.le) f2.le
 have t73:=cost (cost (cost (cost da.le dD.le) dl.le) dt.le) f3.le
 have t74:=cost (cost (cost (cost da.le dD.le) dj.le) dt.le) f3.le
 refine baseFree_loc (k:=3*E.natDegree) (t:=v) e3 f3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ vp vl
 ·omega
 ·omega
 ·omega
 ·rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
 ·rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
 ·rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
 have a1:=natDegree_add_eq_left_of_natDegree_lt (show (a*T*M*E).natDegree < (L*(A*M)).natDegree by omega)
 have a2:=natDegree_add_eq_left_of_natDegree_lt (show (D*T*A*E ^ 2).natDegree < (L*(A*M)+a*T*M*E).natDegree by omega)
 have a3:=natDegree_add_eq_left_of_natDegree_lt (show (a*D*L*T*E ^ 3).natDegree < (L*(A*M)+a*T*M*E+D*T*A*E ^ 2).natDegree by omega)
 rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
private theorem uAz6_Vlt {E L T R V W a b c d g h u j k:F[X]}
 (en:E ≠ 0) (dl:L.natDegree=128) (dt:T.natDegree=64)
 (dv:V.natDegree < E.natDegree) (dw:W.natDegree=2*E.natDegree+32)
 (bn:b ≠ 0)
 (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
 (dh:h.natDegree=0) (dj:j.natDegree=0)
 (pa:udn a) (pb:udn b) (pj:udn j) (pk:udn k)
 (pc:udn c) (pd:udn d) (pg:udn g) (ph:udn h) (pu:udn u)
 (ll:L ^ 2=T+j*L+k)
 (rv:R=V+(a*L+b*T+c)*E)
 (rw0:R ^ 2=W+h*(V*E)+(d*L+g*T+u)*E ^ 2) :
 u56 E R L:=by
 let A:=V+b*T*E
 let M:=(b*h-g)*V*E+b*W
 let D:=b*d-g*a
 have nd0 {p q:F[X]} (dp:p.natDegree=0) (dq:q.natDegree=0):(p*q).natDegree=0:=
  Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by omega))
 have sub0 {p q:F[X]} (dp:p.natDegree=0) (dq:q.natDegree=0):(p-q).natDegree=0:=
  Nat.eq_zero_of_le_zero ((natDegree_sub_le _ _).trans (by omega))
 have nD:D.natDegree=0:=sub0 (nd0 db dd) (nd0 dg da)
 have tn:T ≠ 0:=by intro z;rw [z,natDegree_zero] at dt;omega
 have wn:W ≠ 0:=by intro z;rw [z,natDegree_zero] at dw;omega
 have dA:A.natDegree=E.natDegree+64:=by
  have t:=natDegree_mul (mul_ne_zero bn tn) en
  rw [natDegree_mul bn tn] at t;unfold A
  rw [natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
 have dM:M.natDegree=2*E.natDegree+32:=by
  have hbw:(b*W).natDegree=2*E.natDegree+32:=by rw [natDegree_mul bn wn,db,dw,zero_add]
  have hbhg:(b*h-g).natDegree=0:=sub0 (nd0 db dh) dg
  have h1:((b*h-g)*V*E).natDegree < 2*E.natDegree:=
   lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)) (by omega)
  unfold M;rw [natDegree_add_eq_right_of_natDegree_lt (by omega)];exact hbw
 have Psub {x y:F[X]} (px:udn x) (py:udn y):udn (x-y):=by
  rw [sub_eq_add_neg,CharTwo.neg_eq];exact udn_add px py
 have pD:udn D:=Psub (udn_mul pb pd) (udn_mul pg pa)
 have gram:=gram31_loc en dl dt dA dM da nD dj (by decide) (by decide)
 have nst : ∀ ⦃x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : F[X]⦄,
  udn x₀->udn x₁->udn x₂->udn x₃->udn y₀->udn y₁->udn y₂->udn y₃->
  (x₀ + y₀ * L)*E ^ 3+(x₁ + y₁ * L)*(A+a*L*E)*E ^ 2 +
   (x₂ + y₂ * L)*(M+D*L*E ^ 2)*E+(x₃ + y₃ * L)*(A+a*L*E)*(M+D*L*E ^ 2)=0->
  x₀=0/\x₁=0/\x₂=0/\x₃=0/\y₀=0/\y₁=0/\y₂=0/\y₃=0:=by
  intro x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ he
  have aq:=udn_mul pa q₃;have dq:=udn_mul pD q₃;have ad:=udn_mul pa pD
  have z:=udn_add (udn_add (udn_add (udn_mul pa q₁) (udn_mul pD q₂)) (udn_mul ad p₃)) (udn_mul (udn_mul ad pj) q₃)
  have w:=udn_add (udn_add (udn_add (udn_mul pa p₁) (udn_mul pD p₂)) q₀) (udn_mul (udn_mul ad pk) q₃)
  have ans:=gram (udn_add p₀ (udn_mul z pk)) (udn_add w (udn_mul z pj))
   (udn_add p₁ (udn_mul dq pk)) (udn_add p₂ (udn_mul aq pk))
   (udn_add (udn_add q₁ (udn_mul pD p₃)) (udn_mul dq pj))
   (udn_add (udn_add q₂ (udn_mul pa p₃)) (udn_mul aq pj)) p₃ q₃ (by
    linear_combination he-((a*y₁ + D*y₂ + a*D*x₃ + a*D*j*y₃)*E ^ 3 +
     y₃ * (a*M*E+D*A*E ^ 2+a*D*L*E ^ 3))*ll)
  obtain ⟨z0,z1,z2,z3,z4,z5,rfl,rfl⟩:=ans
  simp only [mul_zero,zero_mul,add_zero] at z2 z3 z4 z5
  simp only [z2,z3,z4,z5,mul_zero,zero_mul,add_zero,zero_add] at z0 z1
  exact ⟨z0,z2,z3,rfl,z1,z4,z5,rfl⟩
 have eqP:A+a*L*E=R-c*E:=by unfold A;rw [rv];ring
 have eqQ:M+D*L*E ^ 2=b*R ^ 2-g*R*E+(g*c-b*u)*E ^ 2:=by unfold M D;rw [rw0,rv];ring
 intro a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ he
 let x₀:=a₀ ^ 256;let x₁:=a₁ ^ 256;let x₂:=a₂ ^ 256;let x₃:=a₃ ^ 256
 let y₀:=b₀ ^ 256;let y₁:=b₁ ^ 256;let y₂:=b₂ ^ 256;let y₃:=b₃ ^ 256
 have src:(x₀ + y₀ * L)*E ^ 3+(x₁ + y₁ * L)*R*E ^ 2+(x₂ + y₂ * L)*R ^ 2*E+(x₃ + y₃ * L)*R ^ 3=0:=by
  unfold x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃;linear_combination he
 clear he
 have pw (x:F[X]):udn (x ^ 256):=⟨_,rfl⟩
 have mx:=Psub (udn_mul pg pc) (udn_mul pb pu)
 have gb:=udn_add pg (udn_mul pc pb)
 have ms:=udn_add mx (udn_mul pc pg)
 have bb:=udn_mul pb pb
 have f₃ : udn (b*x₃):=udn_mul pb (pw _)
 have f₂ : udn (b*x₂ + (g+c*b)*x₃):=udn_add (udn_mul pb (pw _)) (udn_mul gb (pw _))
 have f₁:=Psub (udn_add (udn_mul bb (pw a₁)) (udn_mul pg f₂)) (udn_mul ms f₃)
 have f₀:=udn_add (Psub (udn_add (udn_mul bb (pw a₀)) (udn_mul pc f₁)) (udn_mul mx f₂)) (udn_mul (udn_mul pc mx) f₃)
 have g₃ : udn (b*y₃):=udn_mul pb (pw _)
 have g₂ : udn (b*y₂ + (g+c*b)*y₃):=udn_add (udn_mul pb (pw _)) (udn_mul gb (pw _))
 have g₁:=Psub (udn_add (udn_mul bb (pw b₁)) (udn_mul pg g₂)) (udn_mul ms g₃)
 have g₀:=udn_add (Psub (udn_add (udn_mul bb (pw b₀)) (udn_mul pc g₁)) (udn_mul mx g₂)) (udn_mul (udn_mul pc mx) g₃)
 have resp:=nst f₀ f₁ f₂ f₃ g₀ g₁ g₂ g₃ (by
  rw [eqP,eqQ]
  change (a₀ ^ 256+b₀ ^ 256*L)*E ^ 3+(a₁ ^ 256+b₁ ^ 256*L)*R*E ^ 2 +
   (x₂ + y₂ * L)*R ^ 2*E+(x₃ + y₃ * L)*R ^ 3=0 at src
  linear_combination b*b*src)
 obtain ⟨A0,A1,A2,A3,B0,B1,B2,B3⟩:=resp
 simp only [x₂,x₃,y₂,y₃,bn,mul_eq_zero,or_false,false_or,pow_eq_zero_iff (by decide:256 ≠ 0)] at A3 B3
 simp only [x₂,x₃,y₂,y₃,A3,B3,zero_pow (by decide:256 ≠ 0),mul_zero,add_zero,bn,
  mul_eq_zero,false_or,pow_eq_zero_iff (by decide:256 ≠ 0)] at A2 B2
 simp only [x₂,x₃,y₂,y₃,A2,A3,B2,B3,zero_pow (by decide:256 ≠ 0),mul_zero,add_zero,sub_zero,bn,
  mul_eq_zero,false_or,pow_eq_zero_iff (by decide:256 ≠ 0)] at A1 B1
 simp only [x₂,x₃,y₂,y₃,A1,A2,A3,B1,B2,B3,zero_pow (by decide:256 ≠ 0),mul_zero,add_zero,sub_zero,bn,
  mul_eq_zero,false_or,pow_eq_zero_iff (by decide:256 ≠ 0)] at A0 B0
 exact ⟨A0,A1,A2,A3,B0,B1,B2,B3⟩
private def d32_Akill:BF64:=elt 17997407932053937121
private theorem d32_Akill_mul:d32_Akill*atIndex coT62 6=(atIndex coV62 5) ^ 2:=by decide +kernel
private theorem d32_coT6_ne:atIndex coT62 6 ≠ 0:=by decide +kernel
private theorem d32_PV32_ne :
 (atIndex coV62 4) ^ 2+coh62*atIndex coV62 5+d32_Akill*atIndex coT62 5 ≠ 0:=by decide +kernel
private def d32_c1 (k:ℕ):BF64:=atIndex coW62 k+cog62*atIndex coT62 k+coh62*atIndex coV62 k
private def d32_cH (k:ℕ):BF64:=cob62*atIndex coT62 k+atIndex coV62 k
private def d32_ca2 (k:ℕ):BF64:=(atIndex coc62 (k-1)) ^ 2
private def d32_cHa (k:ℕ):BF64:=atIndex coc62 k
private def d32_w6:BF64:=elt 10985598159504324035
private def d32_w5:BF64:=elt 17028464488596594799
private def d32_w4:BF64:=elt 6194868887746890732
private def d32_w3:BF64:=elt 7957772315013275232
private theorem d32_col0:d32_w6*d32_c1 6+d32_w5*d32_c1 5+d32_w4*d32_c1 4+d32_w3*d32_c1 3=1:=by decide +kernel
private theorem d32_col1:d32_w6*d32_cH 6+d32_w5*d32_cH 5+d32_w4*d32_cH 4+d32_w3*d32_cH 3=0:=by decide +kernel
private theorem d32_col2:d32_w6*d32_ca2 6+d32_w5*d32_ca2 5+d32_w4*d32_ca2 4+d32_w3*d32_ca2 3=0:=by decide +kernel
private theorem d32_col3:d32_w6*d32_cHa 6+d32_w5*d32_cHa 5+d32_w4*d32_cHa 4+d32_w3*d32_cHa 3=0:=by decide +kernel
private theorem coc62_5_eq_one:atIndex coc62 5=1:=by decide +kernel
private theorem drop62_loc (A B:F[X]) (hb:0 < B.natDegree) :
 ∃ K:F[X],K.natDegree=0/\(A-K*B).natDegree ≤ A.natDegree/\
  (A-K*B).natDegree ≠ B.natDegree/\
  (A.natDegree=B.natDegree->(A-K*B).natDegree < B.natDegree):=by
 by_cases h:A.natDegree=B.natDegree
 ·set K:F[X]:=C (A.coeff B.natDegree / B.leadingCoeff)
  set Q:F[X]:=A-K*B
  have bn:B ≠ 0:=by intro z;rw [z,natDegree_zero] at hb;omega
  have hlt:Q.natDegree < B.natDegree:=by
   have le:Q.natDegree<=B.natDegree:=(natDegree_sub_le _ _).trans (max_le h.le (natDegree_C_mul_le _ _))
   apply lt_of_le_of_ne le;intro eq
   have c0:Q.coeff B.natDegree=0:=by
    dsimp only [Q,K]
    rw [coeff_sub,coeff_C_mul,coeff_natDegree,div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr bn),sub_self]
   rw [<- eq,coeff_natDegree,leadingCoeff_eq_zero] at c0;rw [c0,natDegree_zero] at eq;omega
  exact ⟨K,natDegree_C _,by change Q.natDegree<=A.natDegree;omega,by change Q.natDegree ≠ B.natDegree;omega,fun _ => hlt⟩
 ·exact ⟨0,natDegree_zero,by simp,by simpa using h,fun h' => absurd h' h⟩
theorem uDih76_34_nohi [IsAlgClosed F] (η : BF64 →+* F) {e p:F[X]} (en:e ≠ 0) (cop:IsCoprime p e)
 (he:0 < e.natDegree) (gap:p.natDegree=e.natDegree+32) :
 Independent34 e (e*linear η high6+p) (linear η low6)\/
  (12288<=256*p.natDegree/\u56 e (e*linear η high6+p) (linear η low6))\/
  (32<=e.natDegree/\
   ∃ (U' p' : F[X]) (α : F),
    AddPoly U'/\U'.natDegree=32/\U'.coeff 32=α/\α ≠ 0/\
    p'.natDegree<=e.natDegree/\p=e*U' + p'/\
    ((U' + C α * linear η coc62).natDegree=16\/
     (U' + C α * linear η coc62).natDegree=8\/
     (U' + C α * linear η coc62).natDegree=4)):=by
 obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,
  dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
  ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=uASq η
 let L:=linear η low6;let R:=e*linear η high6+p
 have dl:L.natDegree=128:=udv η low6 7 ujt.1 ujt.2
 have dj:j.natDegree=0:=by rw [ej,natDegree_C]
 have wt:=pow_ne_zero 2 en
 have e2:=natDegree_pow e 2
 obtain ⟨K,dK,dv,nv,_⟩:=drop62_loc (e*V₀ + p) e he
 let V:=e*V₀ + p-K*e
 have dv1:V.natDegree<=e.natDegree+32:=
  dv.trans ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) gap.le))
 have nv' : V.natDegree ≠ e.natDegree:=nv
 have vn:V ≠ 0:=by
  intro vz
  have nd:e ∣ p:=⟨K-V₀,by unfold V at vz;linear_combination vz⟩
  have uni:=cop.isUnit_of_dvd' nd (dvd_refl e)
  have:=natDegree_eq_zero_of_isUnit uni
  omega
 have t0:T ≠ 0:=by intro z;rw [z,natDegree_zero] at dt;omega
 have td:=natDegree_mul t0 wt
 let W₁:=e ^ 2*W₀ + p ^ 2-h*p*e
 have ds:W₁.natDegree<=2*e.natDegree+64:=by
  unfold W₁;have:=natDegree_pow p 2
  apply (natDegree_sub_le _ _).trans
  exact max_le ((natDegree_add_le _ _).trans (max_le
   (natDegree_mul_le.trans (by omega)) (by omega)))
   (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
 obtain ⟨A,dA,la,na,_⟩:=drop62_loc W₁ (T*e ^ 2) (by omega)
 have dw1:(W₁ - A*(T*e ^ 2)).natDegree < 2*e.natDegree+64:=by omega
 have dve:=natDegree_mul vn en
 obtain ⟨B,J,dB,dJ,lw,ne,nu⟩:=uAt5 (W₁ - A*(T*e ^ 2)) (V*e) (e ^ 2)
  (by omega) (by omega) (by omega)
 let W:=W₁ - A*(T*e ^ 2)-B*(V*e)-J*e ^ 2
 change W.natDegree<=(W₁ - A*(T*e ^ 2)).natDegree at lw
 change W.natDegree ≠ (V*e).natDegree at ne
 change W.natDegree ≠ (e ^ 2).natDegree at nu
 have nw:W.natDegree < 2*e.natDegree+64:=lw.trans_lt dw1
 have ne' : W.natDegree ≠ V.natDegree+e.natDegree:=by rw [<- dve];exact ne
 have nu' : W.natDegree ≠ 2*e.natDegree:=by rw [<- e2];exact nu
 have wn:W ≠ 0:=by
  intro wz
  have nd:e ∣ p ^ 2:=⟨-e*W₀ + h*p+A*T*e+B*V+J*e,by unfold W W₁ at wz;linear_combination wz⟩
  have uni:=cop.pow_left (m:=2)
  have:=natDegree_eq_zero_of_isUnit (uni.isUnit_of_dvd' nd (dvd_refl e))
  omega
 have pv:V=e*linear η coV62+p-K*e:=by rw [<- eV]
 have pw:W=e ^ 2*linear η coW62+p ^ 2-C (η coh62)*p*e-A*(linear η coT62*e ^ 2)-B*(V*e)-J*e ^ 2:=by
  rw [<- eW,<- eh,<- eT]
 have rv:R=V+(a*L+b*T+(c+K))*e:=by unfold V L R;rw [rr];ring
 have rw0:R ^ 2=W+(h+B)*(V*e)+(d*L+(g+A)*T+(u+J+h*K))*e ^ 2:=by
  unfold W W₁ V L R;rw [add_pow_char _ _ 2,mul_pow,ss];ring
 have ph' : udn (h+B):=u2Q ph (u6g dB)
 have pg' : udn (g+A):=u2Q pg (u6g dA)
 have pc' : udn (c+K):=u2Q pc (u6g dK)
 have pu' : udn (u+J+h*K):=u2Q (u2Q pu (u6g dJ)) (uAiU ph (u6g dK))
 have dh' : (h+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
 have dg' : (g+A).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dg.le dA.le))
 by_cases hVle:V.natDegree<=e.natDegree
 · -- Case 1: V.natDegree < e.natDegree -> W.natDegree = 2 * e.natDegree + 32!
   have hVlt:V.natDegree < e.natDegree:=by omega
   let PV:=linear η coW62+(linear η coV62) ^ 2-C (η coh62)*linear η coV62-A*linear η coT62 +
    (K ^ 2-C (η coh62)*K-J)
   have hW_PV:W=e ^ 2*PV+(V ^ 2-(C (η coh62)+B)*V*e):=by
    have hp_eq:p=(e*linear η coV62+K*e)+V:=by
     rw [pv]
     linear_combination (norm:=(ring_nf;try simp only [show (2:F[X])=0 from CharTwo.two_eq_zero,mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero]))
    rw [pw,hp_eq,add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow,mul_pow]
    unfold PV
    linear_combination (norm:=(ring_nf;try simp only [show (2:F[X])=0 from CharTwo.two_eq_zero,mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero]))
   have hrem_lt:(V ^ 2-(C (η coh62)+B)*V*e).natDegree < 2*e.natDegree:=by
    have d1:(V ^ 2).natDegree=2*V.natDegree:=natDegree_pow V 2
    have d2:((C (η coh62)+B)*V*e).natDegree<=V.natDegree+e.natDegree:=
     natDegree_mul_le.trans ((Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add ((natDegree_add_le _ _).trans (max_le (natDegree_C _).le dB.le)) le_rfl)) le_rfl).trans (by omega))
    exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (by omega) (by omega))
   set a0:F:=A.coeff 0
   have hAC:A=C a0:=eq_C_of_natDegree_eq_zero dA
   have hKconst:(K ^ 2-C (η coh62)*K-J).natDegree=0:=by
    apply Nat.eq_zero_of_le_zero
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) dJ.le)
    ·rw [natDegree_pow];omega
    ·exact (natDegree_C_mul_le _ _).trans dK.le
   have hPV_le64:PV.natDegree<=64:=by
    unfold PV
    have d1:(linear η coW62).natDegree<=16:=ujC η coW62 4 (by decide)
    have d2:((linear η coV62) ^ 2).natDegree<=64:=by rw [natDegree_pow];have:=ujC η coV62 5 (by decide);omega
    have d3:(C (η coh62)*linear η coV62).natDegree<=32:=(natDegree_C_mul_le _ _).trans (ujC η coV62 5 (by decide))
    have d4:(A*linear η coT62).natDegree<=64:=natDegree_mul_le.trans (Nat.add_le_add dA.le (ujC η coT62 6 (by decide)))
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
     ((natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by omega) d2)) (by omega))) d4)) (by omega))
   have hPV64:PV.coeff 64=0:=by
    by_contra hnz64
    have dPV64:64<=PV.natDegree:=le_natDegree_of_ne_zero hnz64
    have hPVn:PV ≠ 0:=by intro hz;rw [hz,natDegree_zero] at dPV64;omega
    have hm:=natDegree_mul (pow_ne_zero 2 en) hPVn
    rw [natDegree_pow] at hm
    rw [hW_PV,natDegree_add_eq_left_of_natDegree_lt (by omega),hm] at nw;omega
   have ha0_eq:a0=η d32_Akill:=by
    unfold PV at hPV64
    rw [hAC,coeff_add,coeff_sub,coeff_sub,coeff_add,
     coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (ujC η coW62 4 (by decide)) (by decide)),zero_add,
     show (64:ℕ)=2*32 by decide,coeff_sq_even_64,
     show (32:ℕ)=2 ^ 5 by decide,uek,
     coeff_C_mul,coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (ujC η coV62 5 (by decide)) (by decide)),
     mul_zero,sub_zero,coeff_C_mul,show (2*2 ^ 5:ℕ)=2 ^ 6 by decide,uek,
     coeff_eq_zero_of_natDegree_lt (by omega:(K ^ 2-C (η coh62)*K-J).natDegree < 2 ^ 6),add_zero] at hPV64
    have h1:a0 * η (atIndex coT62 6)=η (atIndex coV62 5) ^ 2:=(sub_eq_zero.mp hPV64).symm
    have h2 : η d32_Akill * η (atIndex coT62 6)=η (atIndex coV62 5) ^ 2:=by
     rw [<- map_mul,d32_Akill_mul,map_pow]
    exact mul_right_cancel₀ ((map_ne_zero η).mpr d32_coT6_ne) (h1.trans h2.symm)
   have hPV32:PV.coeff 32 ≠ 0:=by
    unfold PV
    rw [hAC,ha0_eq,coeff_add,coeff_sub,coeff_sub,coeff_add,
     coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (ujC η coW62 4 (by decide)) (by decide)),zero_add,
     show (32:ℕ)=2*16 by decide,coeff_sq_even_64,
     show (16:ℕ)=2 ^ 4 by decide,uek,
     coeff_C_mul,show (2*2 ^ 4:ℕ)=2 ^ 5 by decide,uek,
     coeff_C_mul,uek,
     coeff_eq_zero_of_natDegree_lt (by omega:(K ^ 2-C (η coh62)*K-J).natDegree < 2 ^ 5),add_zero]
    simp only [sub_eq_add_neg,CharTwo.neg_eq]
    have h:=(map_ne_zero η).mpr d32_PV32_ne
    simp only [map_add,map_mul,map_pow] at h;exact h
   have hPV_deg:PV.natDegree=32:=by
    apply le_antisymm _ (le_natDegree_of_ne_zero hPV32)
    apply natDegree_le_iff_coeff_eq_zero.mpr;intro m hm
    by_cases hgt64:64 < m
    ·exact coeff_eq_zero_of_natDegree_lt (by omega)
    by_cases heq64:m=64
    ·subst heq64;exact hPV64
    have hnp : ∀ k,m ≠ 2 ^ k:=by
     intro k heq
     rcases (show k<=5\/6<=k by omega) with hk | hk
     ·have:2 ^ k<=32:=Nat.pow_le_pow_right (by decide:0 < 2) hk;omega
     ·have:64<=2 ^ k:=Nat.pow_le_pow_right (by decide:0 < 2) hk;omega
    have hV2m:((linear η coV62) ^ 2).coeff m=0:=by
     by_cases ho:m % 2=1
     ·rw [show m=2*(m / 2)+1 by omega];exact coeff_sq_odd_64 _ _
     ·rw [show m=2*(m / 2) by omega,coeff_sq_even_64]
      have hnp2 : ∀ k,m / 2 ≠ 2 ^ k:=by intro k heq;exact hnp (k+1) (by rw [pow_succ',<- heq];omega)
      rw [linear_coeff_not_pow2_64 η coV62 (m / 2) hnp2,zero_pow (by decide)]
    unfold PV;rw [hAC]
    simp only [coeff_add,coeff_sub,coeff_C_mul,hV2m,
     linear_coeff_not_pow2_64 η coW62 m hnp,linear_coeff_not_pow2_64 η coV62 m hnp,
     linear_coeff_not_pow2_64 η coT62 m hnp,
     coeff_eq_zero_of_natDegree_lt (by omega:(K ^ 2-C (η coh62)*K-J).natDegree < m),
     mul_zero,add_zero,sub_zero]
   have hPVn:PV ≠ 0:=by intro hz;rw [hz,natDegree_zero] at hPV_deg;omega
   have hW_deg32:W.natDegree=2*e.natDegree+32:=by
    have hm:=natDegree_mul (pow_ne_zero 2 en) hPVn
    rw [natDegree_pow,hPV_deg] at hm
    rw [hW_PV,natDegree_add_eq_left_of_natDegree_lt (by omega),hm]
   by_cases he31:e.natDegree<=31
   ·left
    exact uBAw34 en dl dt (V:=V) (W:=W) rfl rfl dn vn wn (by omega) (by omega) (by omega)
     (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
     da db dd dg' dh' pa pb pj pk pm pn pc' pd pg' ph' pu' pt ll tt rv rw0
   ·right;left;refine ⟨by omega,?_⟩
    exact uAz6_Vlt en dl dt hVlt hW_deg32 bn da db dd dg' dh' dj
     pa pb pj pk pc' pd pg' ph' pu' ll rv rw0
 · -- Case 2: e.natDegree < V.natDegree (≤ e.natDegree + 32)!
   have hVgt:e.natDegree < V.natDegree:=by omega
   by_cases big:2*e.natDegree < W.natDegree+32
   ·left
    exact uBAw34 en dl dt (V:=V) (W:=W) rfl rfl dn vn wn (by omega) (by omega) big
     (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
     da db dd dg' dh' pa pb pj pk pm pn pc' pd pg' ph' pu' pt ll tt rv rw0
   ·by_cases hD:b*(h+B)-(g+A) ≠ 0
    ·right;left;refine ⟨by omega,?_⟩
     exact uAz6 (v:=V.natDegree-e.natDegree) en dl dt (V:=V) (W:=W) (by omega)
      (by omega) (by omega) (by omega) bn hD da db dd dg' dh' dj
      pa pb pj pk pc' pd pg' ph' pu' ll rv rw0
    · -- W.natDegree + 32 ≤ 2 * e.natDegree AND b * (h + B) = g + A!
      have hD_eq:b*(h+B)=g+A:=sub_eq_zero.mp (Classical.not_not.mp hD)
      obtain ⟨U,Rm,rl,eq⟩:=uASy e p he
      have rn:Rm ≠ 0:=by
       intro z;have nd:e ∣ p:=⟨U,by rw [<- eq,z,zero_add]⟩
       have:=natDegree_eq_zero_of_isUnit (cop.isUnit_of_dvd' nd (dvd_refl e));omega
      let H:=C (η coh62)+B
      let P:=linear η coW62+U ^ 2-C (η coh62)*U-A*linear η coT62-B*(linear η coV62+U-K)-J
      have idW:W=e ^ 2*P+(Rm ^ 2-H*Rm*e):=by
       rw [pw,pv,<- eq,add_pow_char _ _ 2];unfold H P;ring
      have dhH:H.natDegree=0:=
       Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le (natDegree_C _).le dB.le))
      have dvR:(Rm ^ 2-H*Rm*e).natDegree < 2*e.natDegree:=by
       have dn0:=(natDegree_mul_le (p:=H*Rm) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
       apply lt_of_le_of_lt (natDegree_sub_le _ _);rw [natDegree_pow];omega
      have pz:P=0:=by
       by_contra hp
       have d0:=natDegree_mul (pow_ne_zero 2 en) hp
       rw [natDegree_pow] at d0
       rw [idW,natDegree_add_eq_left_of_natDegree_lt (by omega)] at big;omega
      have hz:H ≠ 0:=by
       intro hz0
       have eb0:B=C (η coh62):=by rw [eq_neg_of_add_eq_zero_right hz0,CharTwo.neg_eq]
       have q:linear η coW62+C (η coh62)*linear η coV62+A*linear η coT62+(J+B*K)+U ^ 2=0:=by
        unfold P at pz;rw [eb0] at pz ⊢
        simp only [sub_eq_add_neg,CharTwo.neg_eq] at pz
        linear_combination pz-C (η coh62)*U*CharTwo.two_eq_zero (R:=F[X])
       have lowj:(J+B*K).natDegree=0:=Nat.eq_zero_of_le_zero
        ((natDegree_add_le _ _).trans (max_le dJ.le (natDegree_mul_le.trans (by omega))))
       obtain ⟨gn,_⟩:=uCWF η A (J+B*K) dA lowj U q
       unfold H at hz0;rw [<- eh] at hz0;rw [hz0,mul_zero] at hD_eq;rw [<- eg] at gn
       exact gn hD_eq.symm
      have hWd:W.natDegree=Rm.natDegree+e.natDegree:=by
       have hR2:(Rm ^ 2).natDegree=2*Rm.natDegree:=natDegree_pow Rm 2
       have hHRe:(H*Rm*e).natDegree=Rm.natDegree+e.natDegree:=by
        rw [natDegree_mul (mul_ne_zero hz rn) en,natDegree_mul hz rn,dhH,zero_add]
       rw [idW,pz,mul_zero,zero_add,natDegree_sub_eq_right_of_natDegree_lt (by omega),hHRe]
      have he32:32<=e.natDegree:=by omega
      have dU:U.natDegree=32:=by
       have hu0:U ≠ 0:=by intro hUz;rw [hUz,mul_zero,add_zero] at eq;rw [<- eq] at gap;omega
       have hm:=natDegree_mul en hu0
       rw [<- eq,natDegree_add_eq_right_of_natDegree_lt (by omega),hm] at gap;omega
      set h0:F:=H.coeff 0
      set a0:F:=A.coeff 0
      set b0:F:=B.coeff 0
      set jb0:F:=(J-B*K).coeff 0
      have hH_C:H=C h0:=eq_C_of_natDegree_eq_zero dhH
      have hA_C:A=C a0:=eq_C_of_natDegree_eq_zero dA
      have hB_C:B=C b0:=eq_C_of_natDegree_eq_zero dB
      have hJB_deg:(J-B*K).natDegree=0:=Nat.eq_zero_of_le_zero
       ((natDegree_sub_le _ _).trans (max_le dJ.le (natDegree_mul_le.trans (by omega))))
      have hJB_C:J-B*K=C jb0:=eq_C_of_natDegree_eq_zero hJB_deg
      have hh0:h0 ≠ 0:=by intro z;apply hz;rw [hH_C,z,map_zero]
      have hEq:U ^ 2+C h0*U=linear η coW62+C a0*linear η coT62+C b0*linear η coV62+C jb0:=by
       have hP' : P=0:=pz;unfold P at hP'
       rw [<- hH_C,<- hA_C,<- hB_C,<- hJB_C];unfold H
       linear_combination (norm:=(ring_nf;try simp only [show (2:F[X])=0 from CharTwo.two_eq_zero,show (4:F[X])=0 by rw [show (4:F[X])=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) hP'
      have hU_pow2 : ∀ m:ℕ,1 ≤ m->(∀ k,m ≠ 2 ^ k)->U.coeff m=0:=by
       intro m
       induction m using Nat.strong_induction_on with
       | ind m ih =>
        intro hm1 hnp
        have hcm:=congrArg (fun q:F[X] => q.coeff m) hEq
        simp only [coeff_add,coeff_C_mul] at hcm
        rw [linear_coeff_not_pow2_64 η coW62 m hnp,linear_coeff_not_pow2_64 η coT62 m hnp,
         linear_coeff_not_pow2_64 η coV62 m hnp,coeff_C_ne_zero (by omega),
         mul_zero,mul_zero,add_zero,add_zero,add_zero] at hcm
        by_cases hodd:m % 2=1
        ·have hm_eq:m=2*(m / 2)+1:=by omega
         have hsq:(U ^ 2).coeff m=0:=by rw [hm_eq];exact coeff_sq_odd_64 U (m / 2)
         rw [hsq,zero_add] at hcm
         exact (mul_eq_zero.mp hcm).resolve_left hh0
        ·have hm_eq:m=2*(m / 2):=by omega
         have hq_np : ∀ k,m / 2 ≠ 2 ^ k:=by
          intro k heq;exact hnp (k+1) (by rw [pow_succ',<- heq];omega)
         have hUq:U.coeff (m / 2)=0:=ih (m / 2) (by omega) (by omega) hq_np
         have hsq:(U ^ 2).coeff m=0:=by
          rw [hm_eq,coeff_sq_even_64,hUq,zero_pow (by decide)]
         rw [hsq,zero_add] at hcm
         exact (mul_eq_zero.mp hcm).resolve_left hh0
      let U':=U-C (U.coeff 0)
      let p':=Rm+C (U.coeff 0)*e
      have hU'_deg:U'.natDegree=32:=by
       unfold U';rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C];omega),dU]
      have hU'_0:U'.coeff 0=0:=by unfold U';simp
      have hU'_pow2 : ∀ m:ℕ,1 ≤ m->(∀ k,m ≠ 2 ^ k)->U'.coeff m=0:=by
       intro m hm1 hnp
       unfold U';rw [coeff_sub,hU_pow2 m hm1 hnp,coeff_C_ne_zero (by omega),sub_zero]
      have hU'_add:AddPoly U':=addPoly_of_pow2_deg U' 5 (by omega) hU'_0 hU'_pow2
      have hp'_deg:p'.natDegree<=e.natDegree:=
       (natDegree_add_le _ _).trans (max_le rl.le (natDegree_C_mul_le _ _))
      have hp_eq:p=e*U' + p':=by rw [<- eq];unfold U' p';ring
      set α : F:=U'.coeff 32
      have hα : α ≠ 0:=by
       intro hz0;have:U'.leadingCoeff=0:=by rw [Polynomial.leadingCoeff,hU'_deg];exact hz0
       have hUz:U'=0:=Polynomial.leadingCoeff_eq_zero.mp this
       rw [hUz,natDegree_zero] at hU'_deg;omega
      let DU:=U' + C α * linear η coc62
      have hDU_le16:DU.natDegree<=16:=by
       have dC:(C α * linear η coc62).natDegree<=32:=(natDegree_C_mul_le _ _).trans (ujC η coc62 5 (by decide))
       have dle32:DU.natDegree<=32:=(natDegree_add_le _ _).trans (max_le hU'_deg.le dC)
       apply natDegree_le_iff_coeff_eq_zero.mpr;intro m hm
       by_cases hgt32:32 < m
       ·exact coeff_eq_zero_of_natDegree_lt (by omega)
       by_cases heq32:m=32
       ·subst heq32;unfold DU;rw [coeff_add,coeff_C_mul,show (32:ℕ)=2 ^ 5 by decide,uek,
         coc62_5_eq_one,map_one,mul_one];exact CharTwo.add_self_eq_zero α
       have hnp : ∀ k,m ≠ 2 ^ k:=by
        intro k heq
        rcases (show k<=4\/5<=k by omega) with hk | hk
        ·have:2 ^ k<=16:=Nat.pow_le_pow_right (by decide:0 < 2) hk;omega
        ·have:32<=2 ^ k:=Nat.pow_le_pow_right (by decide:0 < 2) hk;omega
       unfold DU;rw [coeff_add,coeff_C_mul,hU'_pow2 m (by omega) hnp,
        linear_coeff_not_pow2_64 η coc62 m hnp,mul_zero,add_zero]
      have hDU_pow2 : ∀ m:ℕ,1 ≤ m->(∀ k,m ≠ 2 ^ k)->DU.coeff m=0:=by
       intro m hm1 hnp;unfold DU
       rw [coeff_add,coeff_C_mul,hU'_pow2 m hm1 hnp,linear_coeff_not_pow2_64 η coc62 m hnp,mul_zero,add_zero]
      have hDU_deg:DU.natDegree=16\/DU.natDegree=8\/DU.natDegree=4:=by
       by_cases hc16:DU.coeff 16 ≠ 0
       ·left;exact le_antisymm hDU_le16 (le_natDegree_of_ne_zero hc16)
       push Not at hc16
       have hDU_le8:DU.natDegree<=8:=by
        apply natDegree_le_iff_coeff_eq_zero.mpr;intro m hm
        by_cases hgt:16 < m
        ·exact coeff_eq_zero_of_natDegree_lt (by omega)
        by_cases heq16:m=16
        ·subst heq16;exact hc16
        have hnp : ∀ k,m ≠ 2 ^ k:=by
         intro k heq
         rcases (show k<=3\/4<=k by omega) with hk | hk
         ·have:2 ^ k<=8:=Nat.pow_le_pow_right (by decide:0 < 2) hk;omega
         ·have:16<=2 ^ k:=Nat.pow_le_pow_right (by decide:0 < 2) hk;omega
        exact hDU_pow2 m (by omega) hnp
       by_cases hc8:DU.coeff 8 ≠ 0
       ·right;left;exact le_antisymm hDU_le8 (le_natDegree_of_ne_zero hc8)
       push Not at hc8
       have hDU_le4:DU.natDegree<=4:=by
        apply natDegree_le_iff_coeff_eq_zero.mpr;intro m hm
        by_cases hgt:8 < m
        ·exact coeff_eq_zero_of_natDegree_lt (by omega)
        by_cases heq8:m=8
        ·subst heq8;exact hc8
        have hnp : ∀ k,m ≠ 2 ^ k:=by
         intro k heq
         rcases (show k<=2\/3<=k by omega) with hk | hk
         ·have:2 ^ k<=4:=Nat.pow_le_pow_right (by decide:0 < 2) hk;omega
         ·have:8<=2 ^ k:=Nat.pow_le_pow_right (by decide:0 < 2) hk;omega
        exact hDU_pow2 m (by omega) hnp
       by_cases hc4:DU.coeff 4 ≠ 0
       ·right;right;exact le_antisymm hDU_le4 (le_natDegree_of_ne_zero hc4)
       push Not at hc4
       exfalso
       have hb0_eq:b0=h0 + η coh62:=by
        have h1:C b0=C h0+C (η coh62):=by
         rw [<- hB_C,<- hH_C];unfold H
         linear_combination (norm:=(ring_nf;try simp only [show (2:F[X])=0 from CharTwo.two_eq_zero,mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero]))
        rw [<- map_add] at h1;exact C_injective h1
       have ha0_eq:a0=η cob62*h0 + η cog62:=by
        have h1:C a0=C (η cob62)*C h0+C (η cog62):=by
         rw [<- hA_C,<- hH_C,<- eb,<- eg];unfold H;rw [<- eh]
         linear_combination (norm:=(ring_nf;try simp only [show (2:F[X])=0 from CharTwo.two_eq_zero,mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) -hD_eq
        rw [<- map_mul,<- map_add] at h1;exact C_injective h1
       have hUc (m:ℕ) (hm:1<=m):U.coeff m=U'.coeff m:=by
        unfold U';rw [coeff_sub,coeff_C_ne_zero (by omega),sub_zero]
       have hU32:U.coeff 32=α * η (atIndex coc62 5):=by
        rw [hUc 32 (by decide),coc62_5_eq_one,map_one,mul_one]
       have hU16:U.coeff 16=α * η (atIndex coc62 4):=by
        have h:=hc16;unfold DU at h
        rw [coeff_add,coeff_C_mul,show (16:ℕ)=2 ^ 4 by decide,uek,show (2 ^ 4:ℕ)=16 by decide] at h
        rw [hUc 16 (by decide),eq_neg_of_add_eq_zero_left h,CharTwo.neg_eq]
       have hU8:U.coeff 8=α * η (atIndex coc62 3):=by
        have h:=hc8;unfold DU at h
        rw [coeff_add,coeff_C_mul,show (8:ℕ)=2 ^ 3 by decide,uek,show (2 ^ 3:ℕ)=8 by decide] at h
        rw [hUc 8 (by decide),eq_neg_of_add_eq_zero_left h,CharTwo.neg_eq]
       have hU4:U.coeff 4=α * η (atIndex coc62 2):=by
        have h:=hc4;unfold DU at h
        rw [coeff_add,coeff_C_mul,show (4:ℕ)=2 ^ 2 by decide,uek,show (2 ^ 2:ℕ)=4 by decide] at h
        rw [hUc 4 (by decide),eq_neg_of_add_eq_zero_left h,CharTwo.neg_eq]
       have hU64:U.coeff 64=0:=coeff_eq_zero_of_natDegree_lt (by omega)
       have heq_k (k:ℕ) (hk3:3<=k) (hk6:k<=6) :
        η (d32_c1 k)+h0 * η (d32_cH k) + α ^ 2 * η (d32_ca2 k)+(h0 * α) * η (d32_cHa k)=0:=by
        have hm:=congrArg (fun q:F[X] => q.coeff (2 ^ k)) hEq
        simp only [coeff_add,coeff_C_mul,uek,coeff_C_ne_zero (by positivity:2 ^ k ≠ 0),add_zero] at hm
        rw [show 2 ^ k=2*2 ^ (k-1) by rw [<- pow_succ'];congr 1;omega,coeff_sq_even_64,
         show 2*2 ^ (k-1)=2 ^ k by rw [<- pow_succ'];congr 1;omega,hb0_eq,ha0_eq] at hm
        have hUk:U.coeff (2 ^ k)=α * η (d32_cHa k):=by
         unfold d32_cHa
         interval_cases k
         ·exact hU8
         ·exact hU16
         ·exact hU32
         ·rw [show (2 ^ 6:ℕ)=64 by decide,hU64,show atIndex coc62 6=0 by decide +kernel,map_zero,mul_zero]
        have hUk1:U.coeff (2 ^ (k-1))=α * η (atIndex coc62 (k-1)):=by
         interval_cases k
         ·exact hU4
         ·exact hU8
         ·exact hU16
         ·exact hU32
        rw [hUk,hUk1] at hm
        simp only [d32_c1,d32_cH,d32_ca2,map_add,map_mul,map_pow]
        have h2:(2:F)=0:=CharTwo.two_eq_zero
        linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero]))
         hm
       have e6:=heq_k 6 (by decide) (by decide)
       have e5:=heq_k 5 (by decide) (by decide)
       have e4:=heq_k 4 (by decide) (by decide)
       have e3:=heq_k 3 (by decide) (by decide)
       have h10:(1:F)=0:=by
        have hc0 : η (d32_w6*d32_c1 6+d32_w5*d32_c1 5+d32_w4*d32_c1 4+d32_w3*d32_c1 3)=1:=by
         rw [d32_col0,map_one]
        have hc1 : η (d32_w6*d32_cH 6+d32_w5*d32_cH 5+d32_w4*d32_cH 4+d32_w3*d32_cH 3)=0:=by
         rw [d32_col1,map_zero]
        have hc2 : η (d32_w6*d32_ca2 6+d32_w5*d32_ca2 5+d32_w4*d32_ca2 4+d32_w3*d32_ca2 3)=0:=by
         rw [d32_col2,map_zero]
        have hc3 : η (d32_w6*d32_cHa 6+d32_w5*d32_cHa 5+d32_w4*d32_cHa 4+d32_w3*d32_cHa 3)=0:=by
         rw [d32_col3,map_zero]
        simp only [map_add,map_mul] at hc0 hc1 hc2 hc3
        linear_combination (norm:=(ring_nf;try simp only [show (2:F)=0 from CharTwo.two_eq_zero,mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero]))
         -hc0 + η d32_w6*e6 + η d32_w5*e5 + η d32_w4*e4 + η d32_w3*e3-h0*hc1 - α ^ 2*hc2-(h0 * α)*hc3
       exact one_ne_zero h10
      right;right
      exact ⟨he32,U',p',α,hU'_add,hU'_deg,rfl,hα,hp'_deg,hp_eq,hDU_deg⟩
/-!
## Part 5: `uGap64_34_z0` (`e = 0, p = 64`) with 5-term `decide +kernel` impossibility certificate!
-/
private def low6_7_inv:BF64:=elt 701895650096541993
private theorem low6_7_mul:low6_7_inv*atIndex low6 7=1:=by decide +kernel
private def mu64:Fin 5->BF64
 | 0 => elt 6944911716744871693
 | 1 => elt 6070217474579210879
 | 2 => elt 2689241654347352399
 | 3 => elt 6755460982149676309
 | 4 => elt 16944723443097857908
private def z64_c1 (k:ℕ):BF64:=
 atIndex coW62 k+coh62*atIndex coV62 k+cog62*atIndex coT62 k
private def z64_cg (k:ℕ):BF64:=
 atIndex coV62 k+cob62*atIndex coT62 k
private def z64_cs2 (k:ℕ):BF64:=
 atIndex low6 k*low6_7_inv+(atIndex cou62 (k-1)) ^ 2
private def z64_ct2 (k:ℕ):BF64:=
 (atIndex coc62 (k-1)) ^ 2
private theorem mu64_col0 :
 mu64 0*z64_c1 1+mu64 1*z64_c1 2+mu64 2*z64_c1 3 +
 mu64 3*z64_c1 4+mu64 4*z64_c1 5=1:=by decide +kernel
private theorem mu64_col1 :
 mu64 0*z64_cg 1+mu64 1*z64_cg 2+mu64 2*z64_cg 3 +
 mu64 3*z64_cg 4+mu64 4*z64_cg 5=0:=by decide +kernel
private theorem mu64_col2 :
 mu64 0*z64_cs2 1+mu64 1*z64_cs2 2+mu64 2*z64_cs2 3 +
 mu64 3*z64_cs2 4+mu64 4*z64_cs2 5=0:=by decide +kernel
private theorem mu64_col3 :
 mu64 0*z64_ct2 1+mu64 1*z64_ct2 2+mu64 2*z64_ct2 3 +
 mu64 3*z64_ct2 4+mu64 4*z64_ct2 5=0:=by decide +kernel
private theorem mu64_col4 :
 mu64 0*atIndex cou62 1+mu64 1*atIndex cou62 2+mu64 2*atIndex cou62 3 +
 mu64 3*atIndex cou62 4+mu64 4*atIndex cou62 5=0:=by decide +kernel
private theorem mu64_col5 :
 mu64 0*atIndex coc62 1+mu64 1*atIndex coc62 2+mu64 2*atIndex coc62 3 +
 mu64 3*atIndex coc62 4+mu64 4*atIndex coc62 5=0:=by decide +kernel
private theorem z64_no_WQ (η : BF64 →+* F) (A_L γ b_r g_r:F) (q:F[X]) (dq:q.natDegree=64)
 (hw : ∀ k,1 ≤ k->k ≤ 7->
  (q ^ 2+C γ * q+linear η coW62+C (γ + η coh62)*linear η coV62 +
   C (η cog62 + γ * η cob62)*linear η coT62+C A_L*linear η low6).coeff (2 ^ k)=0)
 (hq : ∀ k,k ≤ 6->
  (C b_r*q+linear η cou62+C g_r*linear η coc62).coeff (2 ^ k)=0):False:=by
 have hlin (xs:List BF64) (k:ℕ):(linear η xs).coeff (2 ^ k)=η (atIndex xs k):=uek η xs k
 have hsq (k:ℕ):(q ^ 2).coeff (2 ^ (k+1))=(q.coeff (2 ^ k)) ^ 2:=by
  rw [uAry,if_pos ⟨2 ^ k,by ring⟩,show 2 ^ (k+1) / 2=2 ^ k by rw [pow_succ];omega]
 have hq6:=hq 6 (by decide)
 simp only [coeff_add,coeff_C_mul,hlin] at hq6
 have hu6:atIndex cou62 6=1:=by decide +kernel
 have hc6:atIndex coc62 6=0:=by decide +kernel
 rw [hu6,hc6,map_one,map_zero,mul_zero,add_zero] at hq6
 have hbr_q6:b_r*q.coeff (2 ^ 6)=1:=CharTwo.add_eq_zero.mp hq6
 have hbr_ne:b_r ≠ 0:=fun z => by rw [z,zero_mul] at hbr_q6;exact zero_ne_one hbr_q6
 let s:=b_r⁻¹
 let t:=g_r*b_r⁻¹
 have hq_k (k:ℕ) (hk:k<=6):q.coeff (2 ^ k)=η (atIndex cou62 k)*s + η (atIndex coc62 k)*t:=by
  have hk':=hq k hk
  simp only [coeff_add,coeff_C_mul,hlin] at hk'
  have h1:b_r*q.coeff (2 ^ k)=η (atIndex cou62 k)+g_r * η (atIndex coc62 k):=by
   rw [add_assoc] at hk';exact CharTwo.add_eq_zero.mp hk'
  calc q.coeff (2 ^ k)=b_r⁻¹ * (b_r*q.coeff (2 ^ k)):=by rw [<- mul_assoc,inv_mul_cancel₀ hbr_ne,one_mul]
   _=b_r⁻¹ * (η (atIndex cou62 k)+g_r * η (atIndex coc62 k)):=by rw [h1]
   _=η (atIndex cou62 k)*s + η (atIndex coc62 k)*t:=by dsimp only [s,t];ring
 have hq6_eq:q.coeff (2 ^ 6)=s:=by
  rw [hq_k 6 (by decide),hu6,hc6,map_one,map_zero];ring
 have hw7:=hw 7 (by decide) (by decide)
 simp only [coeff_add,coeff_C_mul,hlin] at hw7
 have hq7_0:q.coeff (2 ^ 7)=0:=coeff_eq_zero_of_natDegree_lt (by omega)
 have hw7_0:atIndex coW62 7=0:=by decide +kernel
 have hv7_0:atIndex coV62 7=0:=by decide +kernel
 have ht7_0:atIndex coT62 7=0:=by decide +kernel
 have hqsq7:(q ^ 2).coeff (2 ^ 7)=s ^ 2:=by
  rw [show (2:ℕ) ^ 7=2 ^ (6+1) by decide,hsq 6,hq6_eq]
 simp only [hqsq7,hq7_0,hw7_0,hv7_0,ht7_0,
  map_zero,mul_zero,zero_mul,add_zero,zero_add] at hw7
 have hAL:A_L=s ^ 2 * η low6_7_inv:=by
  have h1:A_L * η (atIndex low6 7)=s ^ 2:=(CharTwo.add_eq_zero.mp hw7).symm
  calc A_L=A_L*(η (atIndex low6 7) * η low6_7_inv):=by rw [<- map_mul,mul_comm (atIndex low6 7) low6_7_inv,low6_7_mul,map_one,mul_one]
   _=(A_L * η (atIndex low6 7)) * η low6_7_inv:=by ring
   _=s ^ 2 * η low6_7_inv:=by rw [h1]
 have hrow (k:ℕ) (hk1:1<=k) (hk5:k<=5) :
  η (z64_c1 k) + η (z64_cg k) * γ + η (z64_cs2 k)*s ^ 2 + η (z64_ct2 k)*t ^ 2 +
  η (atIndex cou62 k)*(γ * s) + η (atIndex coc62 k)*(γ * t)=0:=by
  have hwk:=hw k hk1 (by omega)
  simp only [coeff_add,coeff_C_mul,hlin] at hwk
  have hk_eq:k=(k-1)+1:=by omega
  have hq_sq:(q ^ 2).coeff (2 ^ k)=
   (η (atIndex cou62 (k-1))) ^ 2*s ^ 2+(η (atIndex coc62 (k-1))) ^ 2*t ^ 2:=by
   conv_lhs => rw [hk_eq]
   rw [hsq (k-1),hq_k (k-1) (by omega),add_pow_char _ _ 2,mul_pow,mul_pow]
  rw [hq_sq,hq_k k (by omega),hAL] at hwk
  simp only [z64_c1,z64_cg,z64_cs2,z64_ct2,map_add,map_mul,map_pow]
  linear_combination hwk
 have h0:=hrow 1 (by decide) (by decide)
 have h1:=hrow 2 (by decide) (by decide)
 have h2:=hrow 3 (by decide) (by decide)
 have h3:=hrow 4 (by decide) (by decide)
 have h4:=hrow 5 (by decide) (by decide)
 have hcomb :
  η (mu64 0)*(η (z64_c1 1) + η (z64_cg 1) * γ + η (z64_cs2 1)*s ^ 2 + η (z64_ct2 1)*t ^ 2 +
   η (atIndex cou62 1)*(γ * s) + η (atIndex coc62 1)*(γ * t)) +
  η (mu64 1)*(η (z64_c1 2) + η (z64_cg 2) * γ + η (z64_cs2 2)*s ^ 2 + η (z64_ct2 2)*t ^ 2 +
   η (atIndex cou62 2)*(γ * s) + η (atIndex coc62 2)*(γ * t)) +
  η (mu64 2)*(η (z64_c1 3) + η (z64_cg 3) * γ + η (z64_cs2 3)*s ^ 2 + η (z64_ct2 3)*t ^ 2 +
   η (atIndex cou62 3)*(γ * s) + η (atIndex coc62 3)*(γ * t)) +
  η (mu64 3)*(η (z64_c1 4) + η (z64_cg 4) * γ + η (z64_cs2 4)*s ^ 2 + η (z64_ct2 4)*t ^ 2 +
   η (atIndex cou62 4)*(γ * s) + η (atIndex coc62 4)*(γ * t)) +
  η (mu64 4)*(η (z64_c1 5) + η (z64_cg 5) * γ + η (z64_cs2 5)*s ^ 2 + η (z64_ct2 5)*t ^ 2 +
   η (atIndex cou62 5)*(γ * s) + η (atIndex coc62 5)*(γ * t))=0:=by
  rw [h0,h1,h2,h3,h4];ring
 have hc0 : η (mu64 0*z64_c1 1+mu64 1*z64_c1 2+mu64 2*z64_c1 3 +
  mu64 3*z64_c1 4+mu64 4*z64_c1 5)=1:=by rw [mu64_col0,map_one]
 have hc1 : η (mu64 0*z64_cg 1+mu64 1*z64_cg 2+mu64 2*z64_cg 3 +
  mu64 3*z64_cg 4+mu64 4*z64_cg 5)=0:=by rw [mu64_col1,map_zero]
 have hc2 : η (mu64 0*z64_cs2 1+mu64 1*z64_cs2 2+mu64 2*z64_cs2 3 +
  mu64 3*z64_cs2 4+mu64 4*z64_cs2 5)=0:=by rw [mu64_col2,map_zero]
 have hc3 : η (mu64 0*z64_ct2 1+mu64 1*z64_ct2 2+mu64 2*z64_ct2 3 +
  mu64 3*z64_ct2 4+mu64 4*z64_ct2 5)=0:=by rw [mu64_col3,map_zero]
 have hc4 : η (mu64 0*atIndex cou62 1+mu64 1*atIndex cou62 2+mu64 2*atIndex cou62 3 +
  mu64 3*atIndex cou62 4+mu64 4*atIndex cou62 5)=0:=by rw [mu64_col4,map_zero]
 have hc5 : η (mu64 0*atIndex coc62 1+mu64 1*atIndex coc62 2+mu64 2*atIndex coc62 3 +
  mu64 3*atIndex coc62 4+mu64 4*atIndex coc62 5)=0:=by rw [mu64_col5,map_zero]
 simp only [map_add,map_mul] at hc0 hc1 hc2 hc3 hc4 hc5
 have h10:(1:F)=0:=by
  linear_combination hcomb-hc0 - γ * hc1-s ^ 2*hc2-t ^ 2*hc3-(γ * s)*hc4-(γ * t)*hc5
 exact one_ne_zero h10
theorem uGap64_34_z0 [IsAlgClosed F] (η : BF64 →+* F) {e p:F[X]} (en:e ≠ 0)
 (de:e.natDegree=0) (gap:p.natDegree=64) :
 Independent34 e (e*linear η high6+p) (linear η low6)\/
  ∃ Q:F[X],Q ≠ 0/\Q.natDegree ≤ 128/\
   ∀ x:F,(e*linear η high6+p).eval x=0->
    (e ^ 256*linear η low6+p ^ 256).eval x=0->Q.eval x=0:=by
 obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,
  dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
  ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=uASq η
 let L:=linear η low6;let R:=e*linear η high6+p
 have dl:L.natDegree=128:=udv η low6 7 ujt.1 ujt.2
 have he0:e=C (e.coeff 0):=eq_C_of_natDegree_eq_zero de
 set c0:F:=e.coeff 0
 have hc:c0 ≠ 0:=by intro z;apply en;rw [he0,z,map_zero]
 let q:=C c0⁻¹ * p
 have dq:q.natDegree=64:=by unfold q;rw [natDegree_C_mul (inv_ne_zero hc),gap]
 have hpe:p=C c0*q:=by
  unfold q;rw [<- mul_assoc,<- map_mul,mul_inv_cancel₀ hc,map_one,one_mul]
 have du_deg:u.natDegree=16384:=by
  rw [eu,natDegree_pow,udv η cou62 6 (by decide) (by decide +kernel)];norm_num
 have dc_deg:c.natDegree=8192:=by
  rw [ec,natDegree_pow,udv η coc62 5 (by decide) (by decide +kernel)];norm_num
 have dk_deg:k.natDegree=256:=by
  rw [ek,natDegree_pow,udv η cok62 0 (by decide) (by decide +kernel)];norm_num
 have dj0:j.natDegree=0:=by rw [ej,natDegree_C]
 have dm0:m.natDegree=0:=by rw [em,natDegree_C]
 have dn0:n.natDegree=0:=by rw [en0,natDegree_C]
 have t0:T ≠ 0:=by intro z;rw [z,natDegree_zero] at dt;omega
 have dTe:(T*e).natDegree=64:=by rw [natDegree_mul t0 en,dt,de,add_zero]
 have dV1:(e*V₀ + p).natDegree<=64:=
  (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) gap.le)
 obtain ⟨KT,dKT,lKT,nKT,_⟩:=drop62_loc (e*V₀ + p) (T*e) (by omega)
 let V₁:=e*V₀ + p-KT*(T*e)
 have lKT' : V₁.natDegree<=(e*V₀ + p).natDegree:=lKT
 have nKT' : V₁.natDegree ≠ 64:=by rw [<- dTe];exact nKT
 have dV1' : V₁.natDegree < 64:=by omega
 let K0:F[X]:=C (V₁.coeff 0*c0⁻¹)
 have dK0:K0.natDegree=0:=natDegree_C _
 let V:=V₁ - K0*e
 have dK0e:(K0*e).natDegree=0:=Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by omega))
 have dv:V.natDegree < 64:=
  ((natDegree_sub_le _ _).trans (max_le le_rfl (by omega))).trans_lt dV1'
 have hV0:V.coeff 0=0:=by
  unfold V K0;rw [coeff_sub,he0,coeff_C_mul,coeff_C_zero,mul_assoc,inv_mul_cancel₀ hc,mul_one,sub_self]
 have rv:R=V+(a*L+(b+KT)*T+(c+K0))*e:=by unfold V V₁ L R;rw [rr];ring
 have db' : (b+KT).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le db.le dKT.le))
 have pb' : udn (b+KT):=u2Q pb (u6g dKT)
 have pc' : udn (c+K0):=u2Q pc (u6g dK0)
 by_cases vn:V=0
 ·right
  let b':=b+KT
  have db'' : b'.natDegree=0:=db'
  let P256:=b' * q ^ 512+(a+b' * j)*q ^ 256+(c+K0+b' * k)
  have pP:udn P256:=u2Q (u2Q (uAiU pb' ⟨q ^ 2,by ring⟩)
   (uAiU (u2Q pa (uAiU pb' pj)) ⟨q,rfl⟩)) (u2Q pc' (uAiU pb' pk))
  obtain ⟨Q,hQ⟩:=pP
  have daj:(a+b' * j).natDegree=0:=
   Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le da.le (natDegree_mul_le.trans (by omega))))
  have dq512:(q ^ 512).natDegree=32768:=by rw [natDegree_pow,dq]
  have dq256:(q ^ 256).natDegree=16384:=by rw [natDegree_pow,dq]
  have hPne:P256 ≠ 0:=by
   intro z
   by_cases hbz:b'=0
   ·have hrest:(c+K0).natDegree < 16384:=
     (natDegree_add_le _ _).trans_lt (max_lt (by omega) (by omega))
    have daq:(a*q ^ 256).natDegree=16384:=by
     rw [natDegree_mul an (pow_ne_zero 256 (by intro z0;rw [z0,natDegree_zero] at dq;omega)),da,dq256]
    have hPeq:P256=a*q ^ 256+(c+K0):=by unfold P256;rw [hbz];ring
    have hdeg:=congrArg Polynomial.natDegree z
    rw [hPeq,natDegree_add_eq_left_of_natDegree_lt (by omega),daq,natDegree_zero] at hdeg;omega
   ·have hbq:(b' * q ^ 512).natDegree=32768:=by
     rw [natDegree_mul hbz (pow_ne_zero 512 (by intro z0;rw [z0,natDegree_zero] at dq;omega)),db',dq512]
    have hrest:((a+b' * j)*q ^ 256+(c+K0+b' * k)).natDegree < 32768:=by
     refine (natDegree_add_le _ _).trans_lt (max_lt
      (natDegree_mul_le.trans_lt (by rw [daj,dq256];omega))
      ((natDegree_add_le _ _).trans_lt (max_lt ((natDegree_add_le _ _).trans_lt (max_lt (by omega) (by omega)))
       (natDegree_mul_le.trans_lt (by omega)))))
    have hPeq:P256=b' * q ^ 512+((a+b' * j)*q ^ 256+(c+K0+b' * k)):=by unfold P256;ring
    have hdeg:=congrArg Polynomial.natDegree z
    rw [hPeq,natDegree_add_eq_left_of_natDegree_lt (by omega),hbq,natDegree_zero] at hdeg;omega
  have dP:P256.natDegree<=32768:=by
   unfold P256
   refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
    (natDegree_mul_le.trans (by rw [db'',dq512]))
    (natDegree_mul_le.trans (by rw [daj,dq256];omega))))
    ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by omega) (by omega)))
     (natDegree_mul_le.trans (by omega)))))
  have qn:Q ≠ 0:=by intro z;apply hPne;rw [hQ,z,zero_pow (by decide)]
  have qd:Q.natDegree<=128:=by rw [hQ,natDegree_pow] at dP;omega
  refine ⟨Q,qn,qd,fun x hRx hUx => ?_⟩
  have hLx:L.eval x=(q.eval x) ^ 256:=by
   have h1:(e.eval x) ^ 256*L.eval x+(p.eval x) ^ 256=0:=by
    simpa [L,eval_add,eval_mul,eval_pow] using hUx
   rw [he0,eval_C,hpe,eval_mul,eval_C,mul_pow] at h1
   exact mul_left_cancel₀ (pow_ne_zero 256 hc) (CharTwo.add_eq_zero.mp h1)
  have hkey:R=(b' * L ^ 2+(a+b' * j)*L+(c+K0+b' * k))*e:=by
   have hT:T=L ^ 2+j*L+k:=by
    change L ^ 2=T+j*L+k at ll
    have h2:(2:F[X])=0:=CharTwo.two_eq_zero;linear_combination -ll-(j*L+k)*h2
   dsimp only [b'];rw [rv,vn,zero_add,hT];ring
  have hev:=congrArg (eval x) hkey
  have hRx' : R.eval x=0:=hRx
  simp only [eval_add,eval_mul,eval_pow,hRx'] at hev
  have hex:e.eval x ≠ 0:=by rw [he0,eval_C];exact hc
  have h0:=(mul_eq_zero.mp hev.symm).resolve_right hex
  have hQ0:(Q.eval x) ^ 256=0:=by
   rw [<- eval_pow,<- hQ];simp only [P256,eval_add,eval_mul,eval_pow]
   rw [show (q.eval x) ^ 512=((q.eval x) ^ 256) ^ 2 by ring,<- hLx];exact h0
  exact eq_zero_of_pow_eq_zero hQ0
 ·have hvp:0 < V.natDegree:=by
   by_contra h0;apply vn;have hv0:V.natDegree=0:=by omega
   rw [eq_C_of_natDegree_eq_zero hv0,hV0,map_zero]
  have wt:=pow_ne_zero 2 en
  have e2:=natDegree_pow e 2
  have td:=natDegree_mul t0 wt
  let A_L:=KT ^ 2*n
  have dAL:A_L.natDegree=0:=
   Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by rw [natDegree_pow,dKT,dn0]))
  have pAL:udn A_L:=by unfold A_L;rw [pow_two];exact uAiU (uAiU (u6g dKT) (u6g dKT)) pn
  let W₁:=e ^ 2*W₀ + p ^ 2-h*p*e+h*KT*(T*e ^ 2)+h*K0*e ^ 2-A_L*(L*e ^ 2)
  have hW1_deg:W₁.natDegree<=max 64 (2*V.natDegree):=by
   have hp_id:p=V+e*V₀ + KT*(T*e)+K0*e:=by
    unfold V V₁;simp only [CharTwo.sub_eq_add]
    have h2:(2:F[X])=0:=CharTwo.two_eq_zero
    ring_nf;simp only [h2,mul_zero,zero_mul,add_zero,zero_add]
   have hW1_eq:W₁=V ^ 2+e ^ 2*(W₀ + V₀ ^ 2+KT ^ 2*(N+m*T+t)+K0 ^ 2) -
    h*p*e+h*KT*(T*e ^ 2)+h*K0*e ^ 2:=by
    unfold W₁ A_L
    have hp2:p ^ 2=V ^ 2+e ^ 2*V₀ ^ 2+KT ^ 2*T ^ 2*e ^ 2+K0 ^ 2*e ^ 2:=by
     rw [hp_id,add_pow_char _ _ 2,add_pow_char _ _ 2,add_pow_char _ _ 2];ring
    rw [hp2,tt];ring
   rw [hW1_eq]
   have dV2:(V ^ 2).natDegree<=max 64 (2*V.natDegree):=by rw [natDegree_pow];omega
   have dRest:(e ^ 2*(W₀ + V₀ ^ 2+KT ^ 2*(N+m*T+t)+K0 ^ 2)).natDegree<=64:=by
    refine natDegree_mul_le.trans (by rw [e2,de,mul_zero,zero_add];exact (natDegree_add_le _ _).trans (max_le
     ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by omega)
      (by rw [natDegree_pow];omega)))
      (natDegree_mul_le.trans (by rw [natDegree_pow,dKT,mul_zero,zero_add];exact
       (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by omega)
        (natDegree_mul_le.trans (by omega)))) (by rw [et,natDegree_zero];omega))))))
     (by rw [natDegree_pow];omega)))
   have dhp:(h*p*e).natDegree<=64:=
    natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
   have dhKT:(h*KT*(T*e ^ 2)).natDegree<=64:=
    natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
   have dhK0:(h*K0*e ^ 2).natDegree<=0:=
    natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
   exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
    ((natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le dV2 (by omega)))
     (by omega))) (by omega))) (by omega))
  obtain ⟨AT,dAT,lAT,nAT,_⟩:=drop62_loc W₁ (T*e ^ 2) (by omega)
  have nAT' : (W₁ - AT*(T*e ^ 2)).natDegree ≠ 64:=by rw [td,dt,e2,de] at nAT;simpa using nAT
  have hW2_deg:(W₁ - AT*(T*e ^ 2)).natDegree < V.natDegree+64/\
   (W₁ - AT*(T*e ^ 2)).natDegree < 128/\
   (W₁ - AT*(T*e ^ 2)).natDegree ≠ 64:=by
   refine ⟨?_,by omega,nAT'⟩
   by_cases hV32:V.natDegree<=32
   ·omega
   ·omega
  have dve:=natDegree_mul vn en
  obtain ⟨B,dB,lB,nB,_⟩:=drop62_loc (W₁ - AT*(T*e ^ 2)) (V*e) (by omega)
  let W2:=W₁ - AT*(T*e ^ 2)-B*(V*e)
  let J:F[X]:=C (W2.coeff 0*(c0 ^ 2)⁻¹)
  have dJ:J.natDegree=0:=natDegree_C _
  let W:=W2-J*e ^ 2
  have dJe2:(J*e ^ 2).natDegree=0:=Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by omega))
  have lw:W.natDegree<=(W₁ - AT*(T*e ^ 2)).natDegree:=
   (natDegree_sub_le _ _).trans (max_le lB (by omega))
  have hW0:W.coeff 0=0:=by
   unfold W J;rw [coeff_sub,he0,<- C_pow,coeff_C_mul,coeff_C_zero,
    mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 hc),mul_one,sub_self]
  have neW:W.natDegree ≠ (V*e).natDegree:=by
   change W2.natDegree ≠ (V*e).natDegree at nB
   by_cases h20:W2.natDegree=0
   ·have:W.natDegree<=0:=(natDegree_sub_le _ _).trans (max_le (by omega) (by omega));omega
   ·have hweq:W.natDegree=W2.natDegree:=by
     unfold W;rw [sub_eq_add_neg,natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_neg];omega)]
    omega
  have ne64:W.natDegree ≠ 64:=by
   intro h64
   have hVlt:(B*(V*e)).natDegree < 64:=natDegree_mul_le.trans_lt (by omega)
   have hW2eq:W2.natDegree=64:=by
    by_cases h20:W2.natDegree=0
    ·have:W.natDegree<=0:=(natDegree_sub_le _ _).trans (max_le (by omega) (by omega));omega
    ·have hweq:W.natDegree=W2.natDegree:=by
      unfold W;rw [sub_eq_add_neg,natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_neg];omega)]
     omega
   have hW1' : (W₁ - AT*(T*e ^ 2)).natDegree=64:=by
    have:W₁ - AT*(T*e ^ 2)=W2+B*(V*e):=by unfold W2;ring
    rw [this,natDegree_add_eq_left_of_natDegree_lt (by omega)];exact hW2eq
   exact hW2_deg.2.2 hW1'
  have rw0:R ^ 2=W+(h+B)*(V*e) +
   ((d+A_L)*L+(g+AT)*T+(u+J))*e ^ 2:=by
   unfold W W2 W₁ V V₁ L R;rw [add_pow_char _ _ 2,mul_pow,ss]
   simp only [CharTwo.sub_eq_add]
   have h2:(2:F[X])=0:=CharTwo.two_eq_zero
   ring_nf;simp only [h2,mul_zero,zero_mul,add_zero,zero_add]
  have pd' : udn (d+A_L):=u2Q pd pAL
  have pg' : udn (g+AT):=u2Q pg (u6g dAT)
  have ph' : udn (h+B):=u2Q ph (u6g dB)
  have pu' : udn (u+J):=u2Q pu (u6g dJ)
  have dd' : (d+A_L).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dd.le dAL.le))
  have dg' : (g+AT).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dg.le dAT.le))
  have dh' : (h+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  by_cases wn:W ≠ 0
  ·left
   have hwp:0 < W.natDegree:=by
    by_contra h0;apply wn;have hv0:W.natDegree=0:=by omega
    rw [eq_C_of_natDegree_eq_zero hv0,hW0,map_zero]
   exact uBAw34 en dl dt (V:=V) (W:=W) rfl rfl dn vn wn (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    da db' dd' dg' dh' pa pb' pj pk pm pn pc' pd' pg' ph' pu' pt ll tt rv rw0
  ·push Not at wn
   right
   let α:=(g+AT)+(h+B)*(b+KT)
   let β:=(d+A_L)+(h+B)*a + α * j
   let P256:=α * q ^ 512 + β * q ^ 256+(u+J+(h+B)*(c+K0) + α * k)
   have pα : udn α:=u2Q pg' (uAiU ph' pb')
   have pβ : udn β:=u2Q (u2Q pd' (uAiU ph' pa)) (uAiU pα pj)
   have pP:udn P256:=u2Q (u2Q (uAiU pα ⟨q ^ 2,by ring⟩) (uAiU pβ ⟨q,rfl⟩))
    (u2Q (u2Q pu' (uAiU ph' pc')) (uAiU pα pk))
   obtain ⟨Q,hQ⟩:=pP
   have dα : α.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dg'.le (natDegree_mul_le.trans (by omega))))
   have dβ : β.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le dd'.le (natDegree_mul_le.trans (by omega))))
    (natDegree_mul_le.trans (by omega))))
   have dq512:(q ^ 512).natDegree=32768:=by rw [natDegree_pow,dq]
   have dq256:(q ^ 256).natDegree=16384:=by rw [natDegree_pow,dq]
   have hPne:P256 ≠ 0:=by
    intro hPz
    by_cases hαz : α=0
    ·have dAL0:A_L=C (A_L.coeff 0):=eq_C_of_natDegree_eq_zero dAL
     have dAT0:AT=C (AT.coeff 0):=eq_C_of_natDegree_eq_zero dAT
     have dB0:B=C (B.coeff 0):=eq_C_of_natDegree_eq_zero dB
     have dJ0:J=C (J.coeff 0):=eq_C_of_natDegree_eq_zero dJ
     have dK00:K0=C (K0.coeff 0):=eq_C_of_natDegree_eq_zero dK0
     have dKT0:KT=C (KT.coeff 0):=eq_C_of_natDegree_eq_zero dKT
     have dβ0 : β=C (β.coeff 0):=eq_C_of_natDegree_eq_zero dβ
     let γ:=η coh62+B.coeff 0
     obtain ⟨b_r,hb_r⟩:=IsAlgClosed.exists_pow_nat_eq (β.coeff 0) (n:=256) (by decide)
     obtain ⟨g_r,hg_r⟩:=IsAlgClosed.exists_pow_nat_eq γ (n:=256) (by decide)
     obtain ⟨j_r,hj_r⟩:=IsAlgClosed.exists_pow_nat_eq (J.coeff 0 + γ * K0.coeff 0) (n:=256) (by decide)
     have hQroot:(C b_r*q+linear η cou62+C g_r*linear η coc62+C j_r) ^ 256=P256:=by
      rw [show (256:ℕ)=2 ^ 8 by decide]
      simp only [add_pow_char_pow _ _ 2,mul_pow,<- C_pow]
      rw [show (2 ^ 8:ℕ)=256 by decide,hb_r,hg_r,hj_r]
      dsimp only [P256]
      rw [hαz,zero_mul,zero_add,zero_mul,add_zero,dβ0,eu,ec,eh,dB0,dJ0,dK00]
      simp only [γ,map_add,map_mul,coeff_C_zero]
      ring
     have hQeq0:C b_r*q+linear η cou62+C g_r*linear η coc62+C j_r=0:=
      eq_zero_of_pow_eq_zero (hQroot.trans hPz)
     have hAT_eq:AT+(h+B)*KT=g+(h+B)*b:=by
      have h1:(g+AT)+(h+B)*(b+KT)=0:=hαz
      have h2:(2:F[X])=0:=CharTwo.two_eq_zero
      linear_combination h1-(g+(h+B)*b)*h2
     have hw_id:e ^ 2*(q ^ 2+C γ * q+linear η coW62+C (γ + η coh62)*linear η coV62 +
      C (η cog62 + γ * η cob62)*linear η coT62+C (A_L.coeff 0)*linear η low6 +
      C (η coh62*K0.coeff 0+B.coeff 0*K0.coeff 0+J.coeff 0))=0:=by
      have heq:W=e ^ 2*(q ^ 2+C γ * q+linear η coW62+C (γ + η coh62)*linear η coV62 +
       C (η cog62 + γ * η cob62)*linear η coT62+C (A_L.coeff 0)*linear η low6 +
       C (η coh62*K0.coeff 0+B.coeff 0*K0.coeff 0+J.coeff 0)):=by
       have h2:(2:F[X])=0:=CharTwo.two_eq_zero
       have hTcoeff:C (η cog62 + γ * η cob62)=AT+(h+B)*KT:=by
        rw [hAT_eq,eg,eb,eh,dB0];simp only [γ,map_add,map_mul,coeff_C_zero]
       unfold W W2 W₁ V V₁ L
       rw [hTcoeff,eW,eV,eT,eh,dAL0,dB0,dJ0,dK00,hpe,he0]
       simp only [γ,map_add,map_mul,CharTwo.sub_eq_add,coeff_C_zero]
       ring_nf;simp only [h2,mul_zero,zero_mul,add_zero,zero_add]
      rw [<- heq,wn]
     have hw_poly:=(mul_eq_zero.mp hw_id).resolve_left (pow_ne_zero 2 en)
     refine z64_no_WQ η (A_L.coeff 0) γ b_r g_r q dq ?_ ?_
     ·intro k hk1 hk7
      have h1:=congrArg (fun f:F[X] => f.coeff (2 ^ k)) hw_poly
      rw [coeff_add,coeff_C,if_neg (by positivity),add_zero,coeff_zero] at h1
      exact h1
     ·intro k hk6
      have h1:=congrArg (fun f:F[X] => f.coeff (2 ^ k)) hQeq0
      rw [coeff_add,coeff_C,if_neg (by positivity),add_zero,coeff_zero] at h1
      exact h1
    ·have hαq:(α * q ^ 512).natDegree=32768:=by
      rw [natDegree_mul hαz (pow_ne_zero 512 (by intro z;rw [z,natDegree_zero] at dq;omega)),dα,dq512]
     have hrest:(β * q ^ 256+(u+J+(h+B)*(c+K0) + α * k)).natDegree < 32768:=by
      have dcK:(c+K0).natDegree<=8192:=(natDegree_add_le _ _).trans (max_le (by omega) (by omega))
      refine (natDegree_add_le _ _).trans_lt (max_lt
       (natDegree_mul_le.trans_lt (by rw [dβ,dq256];omega))
       ((natDegree_add_le _ _).trans_lt (max_lt ((natDegree_add_le _ _).trans_lt (max_lt
        ((natDegree_add_le _ _).trans_lt (max_lt (by omega) (by omega)))
        (natDegree_mul_le.trans_lt (by omega))))
        (natDegree_mul_le.trans_lt (by omega)))))
     have hPeq:P256=α * q ^ 512+(β * q ^ 256+(u+J+(h+B)*(c+K0) + α * k)):=by
      unfold P256;ring
     have:=congrArg Polynomial.natDegree hPz
     rw [hPeq,natDegree_add_eq_left_of_natDegree_lt (by omega),hαq,natDegree_zero] at this;omega
   have dP:P256.natDegree<=32768:=by
    unfold P256
    have dcK:(c+K0).natDegree<=8192:=(natDegree_add_le _ _).trans (max_le (by omega) (by omega))
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
     (natDegree_mul_le.trans (by rw [dα,dq512]))
     (natDegree_mul_le.trans (by rw [dβ,dq256];omega))))
     ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le (by omega) (by omega)))
      (natDegree_mul_le.trans (by omega))))
      (natDegree_mul_le.trans (by omega)))))
   have qn:Q ≠ 0:=by intro z;apply hPne;rw [hQ,z,zero_pow (by decide)]
   have qd:Q.natDegree<=128:=by rw [hQ,natDegree_pow] at dP;omega
   refine ⟨Q,qn,qd,fun x hRx hUx => ?_⟩
   have hLx:L.eval x=(q.eval x) ^ 256:=by
    have h1:(e.eval x) ^ 256*L.eval x+(p.eval x) ^ 256=0:=by
     simpa [L,eval_add,eval_mul,eval_pow] using hUx
    rw [he0,eval_C,hpe,eval_mul,eval_C,mul_pow] at h1
    exact mul_left_cancel₀ (pow_ne_zero 256 hc) (CharTwo.add_eq_zero.mp h1)
   have hkey:R ^ 2+(h+B)*(R*e)=
    (α * L ^ 2 + β * L+(u+J+(h+B)*(c+K0) + α * k))*e ^ 2:=by
    have hV:V=R+(a*L+(b+KT)*T+(c+K0))*e:=by
     rw [rv,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    have hT:T=L ^ 2+j*L+k:=by
     change L ^ 2=T+j*L+k at ll
     have h2:(2:F[X])=0:=CharTwo.two_eq_zero;linear_combination -ll-(j*L+k)*h2
    have h2:(2:F[X])=0:=CharTwo.two_eq_zero
    dsimp only [α,β]
    linear_combination rw0+wn+(h+B)*e*hV+((g+AT)+(h+B)*(b+KT))*e ^ 2*hT +
     (h+B)*(R*e)*h2
   have hev:=congrArg (eval x) hkey
   have hRx' : R.eval x=0:=hRx
   simp only [eval_add,eval_mul,eval_pow,hRx',zero_pow (by decide:2 ≠ 0),zero_mul,mul_zero,add_zero] at hev
   have hex:e.eval x ≠ 0:=by rw [he0,eval_C];exact hc
   have h0:=(mul_eq_zero.mp hev.symm).resolve_right (pow_ne_zero 2 hex)
   have hQ0:(Q.eval x) ^ 256=0:=by
    rw [<- eval_pow,<- hQ];simp only [P256,eval_add,eval_mul,eval_pow]
    rw [show (q.eval x) ^ 512=((q.eval x) ^ 256) ^ 2 by ring,<- hLx];exact h0
   exact eq_zero_of_pow_eq_zero hQ0
end Narrow35
namespace G5Gap8Grid44
section Grid44
variable {F : Type} [Field F] [CharP F 2]
private theorem uq5_44 [PerfectRing F 2] (i:ℕ) (p:F[X]) :
 ∃ q:F[X],residue 256 i p=Polynomial.X ^ i*q ^ 256:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq =>
  obtain ⟨a,ea⟩:=hp;obtain ⟨b,eb⟩:=hq
  exact ⟨a+b,by rw [residue_add,ea,eb,show (256:ℕ)=2 ^ 8 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c =>
  by_cases eq:n % 256=i
  ·have h:residue 256 i (monomial n c)=monomial n c:=by
    ext j;by_cases k:n=j
    ·subst j;simp [coeff_residue,eq]
    ·simp [coeff_residue,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[8]) c
   have d:z ^ 256=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 8
   refine ⟨C z*Polynomial.X ^ (n / 256),?_⟩
   rw [h,<- C_mul_X_pow_eq_monomial,mul_pow,<- map_pow,d,<- pow_mul,mul_left_comm,<- pow_add,
    show i+n / 256*256=n by omega]
  ·refine ⟨0,?_⟩
   rw [zero_pow (by decide:(256:ℕ) ≠ 0),mul_zero]
   ext j;by_cases k:n=j
   ·subst j;simp [coeff_residue,eq]
   ·simp [coeff_residue,coeff_monomial,k]
private def project44 (i:ℕ) (p:F[X][X]):F[X][X]:=
 AddMonoidAlgebra.ofCoeff (p.coeff.filter (fun n => n % 256=i))
private theorem coeff_project44 (i:ℕ) (p:F[X][X]) (n:ℕ) :
 (project44 i p).coeff n=if n % 256=i then p.coeff n else 0:=by
 rw [project44,AddMonoidAlgebra.coeff_ofCoeff,Finsupp.filter_apply]
private theorem project44_add (i:ℕ) (p q:F[X][X]) :
 project44 i (p+q)=project44 i p+project44 i q:=by
 ext n;simp only [coeff_project44,coeff_add];split_ifs <;> simp
private theorem project44_C_mul (i:ℕ) (a:F[X]) (p:F[X][X]) :
 project44 i (C a*p)=C a*project44 i p:=by
 ext n;simp only [coeff_project44,coeff_C_mul];split_ifs <;> simp
private theorem project44_X_pow (i:ℕ) (p:F[X][X]) :
 project44 i (X ^ 256*p)=X ^ 256*project44 i p:=by
 ext n;simp only [coeff_project44,coeff_X_pow_mul'];split_ifs <;> simp <;> omega
private theorem project44_dvd (i:ℕ) {p:F[X][X]} (dv:(X+C X) ^ 256 ∣ p) :
 (project44 i p).eval X=0:=by
 obtain ⟨v,rfl⟩:=dv
 rw [show (256:ℕ)=2 ^ 8 by decide,add_pow_char_pow _ _ 2,show (2:ℕ) ^ 8=256 by decide,
  add_mul,<- map_pow,project44_add,project44_X_pow,project44_C_mul]
 simp [CharTwo.add_self_eq_zero]
private theorem project44_here (i:ℕ) (p a:F[X]) :
 (project44 i (C a*here p)).eval X=a*residue 256 i p:=by
 have eq:project44 i (here p)=here (residue 256 i p):=by
  ext n;simp only [coeff_project44,here,coeff_map,coeff_residue];split_ifs <;> simp
 rw [project44_C_mul,eq,eval_mul,eval_C,here,eval_map,eval₂_C_X]
private theorem swapHere44 (p:F[X]):Bivariate.swap (here p)=C p:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq => simp only [here,Polynomial.map_add,map_add] at *;rw [hp,hq]
 | monomial j x =>
  rw [<- C_mul_X_pow_eq_monomial]
  simp only [here,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
   map_mul,map_pow,Bivariate.swap_C_C,Bivariate.swap_Y]
private theorem swapStep44 (p:F[X]):Bivariate.swap (step p)=step p:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq => simp only [step,here,Polynomial.map_add,add_comp,map_add] at *;rw [hp,hq]
 | monomial j x =>
  rw [<- C_mul_X_pow_eq_monomial]
  simp only [step,here,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
   mul_comp,C_comp,pow_comp,X_comp,map_mul,map_pow,map_add,Bivariate.swap_C_C,Bivariate.swap_Y,
   Bivariate.swap_C,add_comm]
private theorem swapCoeff44 (p:F[X][X]) (i j:ℕ) :
 ((Bivariate.swap p).coeff i).coeff j=(p.coeff j).coeff i:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
 | monomial n p =>
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
  | monomial m c =>
   rw [Bivariate.swap_monomial_monomial]
   by_cases hi:m=i <;> by_cases hj:n=j <;> simp [coeff_monomial,Finsupp.single_apply, *]
private theorem allShift44 {R:Finset F} (P:F[X][X])
 (small:(Bivariate.swap P).natDegree < R.card)
 (zero : ∀ x ∈ R,X ^ 256 ∣ P.map (evalRingHom x)) :
 (X+C X) ^ 256 ∣ taylorAlgHom X P:=by
 have u:X ^ 256 ∣ P:=by
  apply X_pow_dvd_iff.mpr;intro j hj
  apply vanish_on _ R
  ·apply lt_of_le_of_lt _ small
   apply natDegree_le_iff_coeff_eq_zero.mpr;intro i hi
   rw [<- swapCoeff44,coeff_eq_zero_of_natDegree_lt hi,coeff_zero]
  ·intro x hx
   have h:=X_pow_dvd_iff.mp (zero x hx) j hj;simpa using h
 simpa using _root_.map_dvd (taylorAlgHom X) u
private theorem undo44 (p:F[X]):taylorAlgHom X (step p)=here p:=by
 change taylor X (taylor X (here p))=_
 rw [taylor_taylor,CharTwo.add_self_eq_zero,taylor_zero]
private theorem spread44 (p:F[X]) (add:AddPoly p) :
 taylorAlgHom X (here p)=C p+here p:=by
 have a:=add (F[X][X]) (C.comp C) (C X) X
 have b:eval₂RingHom ((C:F[X] →+* F[X][X]).comp C) (C X)=C.comp (RingHom.id F[X]):=by ext <;> simp
 have c:eval₂RingHom ((C:F[X] →+* F[X][X]).comp C) X=mapRingHom C:=by ext <;> simp
 have d:eval₂RingHom ((C:F[X] →+* F[X][X]).comp C) (C X+X)=
  (taylorAlgHom X).toRingHom.comp (mapRingHom C):=by
  have et (v:F[X][X]):(taylorAlgHom X) v=taylor X v:=rfl
  ext <;> simp [et,taylor_apply,add_comm]
 exact (DFunLike.congr_fun d p).symm.trans (a.trans
  (congrArg₂ (· + ·) (DFunLike.congr_fun b p) (DFunLike.congr_fun c p)))
variable {S : Source F} {p h l : F[X]}
private def loc44 (w:Fin 4->Fin 4->F[X]) (e p h l:F[X]):F[X][X]:=
 ∑ i,∑ j,step (w i j)*(C e*here h+C p) ^ i.val*C e ^ (3-i.val)*here l ^ j.val
private theorem loc44_deg {w:Fin 4->Fin 4->F[X]} {e:F[X]} {k d:ℕ}
 (dw : ∀ i j,(w i j).natDegree ≤ k) (de:e.natDegree ≤ d) (dp:p.natDegree ≤ d) :
 (Bivariate.swap (loc44 w e p h l)).natDegree<=k+3*d:=by
 simp only [loc44,map_sum,map_mul,map_add,map_pow,swapStep44,swapHere44,Bivariate.swap_C]
 apply natDegree_sum_le_of_forall_le;intro i _
 apply natDegree_sum_le_of_forall_le;intro j _
 have m:(here e*C h+here p).natDegree<=d:=
  (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans
   (by rw [natDegree_C,add_zero];exact (here_deg e).trans de)) ((here_deg p).trans dp))
 apply natDegree_mul_le.trans
 rw [natDegree_pow,natDegree_C,mul_zero,add_zero]
 apply natDegree_mul_le.trans
 rw [natDegree_pow]
 apply (Nat.add_le_add natDegree_mul_le (Nat.mul_le_mul_left _ ((here_deg e).trans de))).trans
 rw [natDegree_pow]
 apply (Nat.add_le_add_right (Nat.add_le_add ((step_deg _).trans (dw i j)) (Nat.mul_le_mul_left _ m)) _).trans
 rw [add_assoc,<- add_mul,show i.val+(3-i.val)=3 by omega]
private theorem evalLoc44 {A:Type} [CommRing A] (σ : F →+* A) (x y:A)
 (w:Fin 4->Fin 4->F[X]) (e p h l:F[X]) :
 see σ y x (loc44 w e p h l)=
 ∑ i,∑ j,(w i j).eval₂ σ (x+y)*(e.eval₂ σ x*h.eval₂ σ y+p.eval₂ σ x) ^ i.val *
  (e.eval₂ σ x) ^ (3-i.val)*(l.eval₂ σ y) ^ j.val:=by
 simp only [loc44,map_sum,map_mul,map_add,map_pow,see_here,see_step,see_eval,add_comm]
private theorem loc44_zero {w:Fin 4->Fin 4->F[X]} (f:Frame S 256 8192 h l p)
 (rel:(∑ i,∑ j,w i j*h ^ i.val*S.U ^ j.val*(S.e ^ 256) ^ (3-j.val))=0)
 (x:F) (hx:S.J.eval x=0/\S.U.eval x=0/\S.e.eval x ≠ 0) :
 X ^ 256 ∣ (loc44 w S.e p h l).map (evalRingHom x):=by
 let I:=Ideal.span ({(X:F[X]) ^ 256}:Set F[X])
 let A:=F[X] ⧸ I
 let q:F[X] →+* A:=Ideal.Quotient.mk I
 rw [<- Ideal.mem_span_singleton,<- Ideal.Quotient.eq_zero_iff_mem]
 change q _=0
 rcases subsingleton_or_nontrivial A with hs | ht
 ·exact Subsingleton.elim _ _
 letI:Nontrivial A:=ht
 let σ : F →+* A:=q.comp C
 let y:=q X
 let a:=σ x
 haveI:CharP A 2:=charP_of_injective_ringHom σ.injective 2
 have nil:y ^ (2 ^ 8)=0:=by
  unfold y;rw [<- map_pow]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have ev (t:F[X]):t.eval₂ σ a=σ (t.eval x):=eval₂_at_apply _ _
 have hu:IsUnit (S.e.eval₂ σ a):=by rw [ev];exact (isUnit_iff_ne_zero.mpr hx.2.2).map σ
 have hj:S.e.eval₂ σ a*h.eval₂ σ a=p.eval₂ σ a:=by
  have z:S.J.eval₂ σ a=0:=by rw [ev,hx.1,map_zero]
  rw [f.ej,eval₂_add,eval₂_mul,mul_comm] at z
  simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
 have hh:S.e.eval₂ σ a*h.eval₂ σ y+p.eval₂ σ a=S.e.eval₂ σ a*h.eval₂ σ (a+y):=by
  rw [f.high A σ a y,<- hj,mul_add,add_comm]
 have u:S.U.eval₂ σ (a+y)=l.eval₂ σ y*(S.e.eval₂ σ a) ^ 256:=by
  have z:S.U.eval₂ σ a=0:=by rw [ev,hx.2.1,map_zero]
  rw [f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow] at z
  rw [f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,f.low A σ a y,
   show (256:ℕ)=2 ^ 8 by decide,step_pow σ a y 8 nil,step_pow σ a y 8 nil]
  linear_combination z
 have evQ:(q.comp (mapRingHom (evalRingHom x)))=(see σ y a):=by ext <;> simp [see,σ,a,y]
 change (q.comp (mapRingHom (evalRingHom x))) (loc44 w S.e p h l)=0
 rw [evQ,evalLoc44,hh]
 apply (hu.pow 768).mul_right_inj.mp
 rw [mul_zero]
 have vv:=congrArg (eval₂RingHom σ (a+y)) rel
 simp only [map_zero,map_sum,map_mul,map_pow,coe_eval₂RingHom,u,
  show (256:ℕ)=2 ^ 8 by decide,step_pow σ a y 8 nil] at vv
 rw [<- mul_zero ((S.e.eval₂ σ a) ^ 3),<- vv]
 simp only [Finset.mul_sum]
 apply Finset.sum_congr rfl;intro i _
 apply Finset.sum_congr rfl;intro j _
 rw [mul_pow,mul_pow]
 have ri:=show i.val+(3-i.val)=3 by omega
 have rj:=show j.val+(3-j.val)=3 by omega
 generalize (S.e.eval₂ σ a)=v
 have i2:v ^ i.val*v ^ (3-i.val)=v ^ 3:=by rw [<- pow_add,ri]
 have j2:(v ^ (2 ^ 8)) ^ j.val*(v ^ (2 ^ 8)) ^ (3-j.val)=v ^ 768:=by
  rw [<- pow_add,rj,<- pow_mul];rfl
 linear_combination (w i j).eval₂ σ (a+y)*(h.eval₂ σ (a+y)) ^ i.val*(l.eval₂ σ y) ^ j.val *
  (v ^ 768*i2-v ^ 3*j2)
def Independent44 (e r L:F[X]):Prop:=
 ∀ w:Fin 4->Fin 4->F[X],
  (∑ i:Fin 4,∑ j:Fin 4,(w i j) ^ 256*L ^ j.val*r ^ i.val*e ^ (3-i.val))=0->
  ∀ i j,w i j=0
private def expand44 (e r L:F[X]) (u:Fin 4->Fin 4->F[X]):F[X][X]:=
 ∑ i:Fin 4,∑ j:Fin 4,C (L ^ j.val*r ^ i.val*e ^ (3-i.val))*here (u i j)
private theorem kill44 [PerfectRing F 2] {e r L:F[X]} (ind:Independent44 e r L)
 (u:Fin 4->Fin 4->F[X]) (van:(X+C X) ^ 256 ∣ expand44 e r L u) :
 ∀ i j,u i j=0:=by
 have pass (t:ℕ) : ∀ i j,residue 256 t (u i j)=0:=by
  have z:=project44_dvd t van
  have hproj : ∀ (s:Finset (Fin 4)) (g:Fin 4->F[X][X]),
   project44 t (∑ x ∈ s,g x)=∑ x ∈ s,project44 t (g x):=by
   intro s g;induction s using Finset.cons_induction with
   | empty => ext n;simp [coeff_project44]
   | cons a s ha ih => rw [Finset.sum_cons,Finset.sum_cons,project44_add,ih]
  have heval : ∀ (s:Finset (Fin 4)) (g:Fin 4->F[X][X]),
   (∑ x ∈ s,g x).eval X=∑ x ∈ s,(g x).eval X:=fun s g =>
   map_sum (evalRingHom X) g s
  simp only [expand44,hproj,heval,project44_here] at z
  choose q hq using fun i j => uq5_44 t (u i j)
  have hsum:(∑ i:Fin 4,∑ j:Fin 4,(q i j) ^ 256*L ^ j.val*r ^ i.val*e ^ (3-i.val))=0:=by
   apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R:=F)))
   rw [mul_zero,Finset.mul_sum]
   rw [<- z]
   apply Finset.sum_congr rfl;intro i _
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl;intro j _
   rw [hq i j];ring
  have hq0:=ind q hsum
  intro i j;rw [hq i j,hq0 i j,zero_pow (by decide:(256:ℕ) ≠ 0),mul_zero]
 intro i j;ext n
 simpa using congrArg (fun p:F[X] => p.coeff n) (pass (n % 256) i j)
private def shifted44 (w:Fin 4->Fin 4->F[X]) (h l:F[X]) (i j:Fin 4):F[X]:=
 ∑ a:Fin 4,∑ b:Fin 4,
  if i.val<=a.val/\j.val<=b.val then
   ((a.val.choose i.val*b.val.choose j.val:ℕ):F[X]) *
    w a b*h ^ (a.val-i.val)*l ^ (b.val-j.val)
  else 0
private theorem ident44 {e:F[X]} (w:Fin 4->Fin 4->F[X]) (hh:AddPoly h) (ll:AddPoly l) :
 taylorAlgHom X (loc44 w e p h l)=expand44 e (e*h+p) l (shifted44 w h l):=by
 have ct (v:F[X]):taylorAlgHom X (C v)=C v:=taylor_C _ _
 have p_eq : ∀ a:Fin 4,
  (C e*(C h+here h)+C p) ^ a.val*C e ^ (3-a.val)=
  ∑ i:Fin 4,if i.val<=a.val then
   C ((a.val.choose i.val:ℕ):F[X])*C (e*h+p) ^ i.val*C e ^ (3-i.val)*here h ^ (a.val-i.val)
  else 0:=by
  intro a
  have hsplit:C e*(C h+here h)+C p=C (e*h+p)+C e*here h:=by
   simp only [map_add,map_mul];ring
  rw [hsplit,add_pow]
  have hsum : ∑ m ∈ Finset.range (a.val+1),
   C (e*h+p) ^ m*(C e*here h) ^ (a.val-m) * ↑(a.val.choose m)*C e ^ (3-a.val)=
   ∑ i:Fin 4,if i.val<=a.val then
    C ((a.val.choose i.val:ℕ):F[X])*C (e*h+p) ^ i.val*C e ^ (3-i.val)*here h ^ (a.val-i.val)
   else 0:=by
   rw [Finset.sum_ite,Finset.sum_const_zero,add_zero]
   refine Finset.sum_bij (fun m hm => ⟨m,by have:=Finset.mem_range.mp hm;omega⟩)
    (fun m hm => Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp only;have:=Finset.mem_range.mp hm;omega⟩)
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun i hi => ⟨i.val,Finset.mem_range.mpr (by have:=(Finset.mem_filter.mp hi).2;omega),by ext;rfl⟩)
    (fun m hm => ?_)
   have hm' : m<=a.val:=by have:=Finset.mem_range.mp hm;omega
   have hpow:C e ^ (a.val-m)*C e ^ (3-a.val)=C e ^ (3-m):=by
    rw [<- pow_add];congr 1;omega
   rw [mul_pow,map_natCast]
   linear_combination C (e*h+p) ^ m*here h ^ (a.val-m) * ↑(a.val.choose m)*hpow
  rw [Finset.sum_mul];exact hsum
 have l_eq : ∀ b:Fin 4,
  (C l+here l) ^ b.val=
  ∑ j:Fin 4,if j.val<=b.val then
   C ((b.val.choose j.val:ℕ):F[X])*C l ^ j.val*here l ^ (b.val-j.val)
  else 0:=by
  intro b
  rw [add_pow,Finset.sum_ite,Finset.sum_const_zero,add_zero]
  refine Finset.sum_bij (fun m hm => ⟨m,by have:=Finset.mem_range.mp hm;omega⟩)
   (fun m hm => Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp only;have:=Finset.mem_range.mp hm;omega⟩)
   (fun _ _ _ _ h => congrArg Fin.val h)
   (fun j hj => ⟨j.val,Finset.mem_range.mpr (by have:=(Finset.mem_filter.mp hj).2;omega),by ext;rfl⟩)
   (fun m _ => by rw [map_natCast];ring)
 unfold loc44 expand44 shifted44
 simp only [map_sum,map_mul,map_add,map_pow,ct,undo44,spread44 _ hh,spread44 _ ll]
 have h1 : ∀ a b:Fin 4,
  here (w a b)*(C e*(C h+here h)+C p) ^ a.val*C e ^ (3-a.val)*(C l+here l) ^ b.val=
  ∑ i:Fin 4,∑ j:Fin 4,
   C l ^ j.val*C (e*h+p) ^ i.val*C e ^ (3-i.val) *
    here (if i.val<=a.val/\j.val<=b.val then
     ((a.val.choose i.val*b.val.choose j.val:ℕ):F[X]) *
      w a b*h ^ (a.val-i.val)*l ^ (b.val-j.val)
    else 0):=by
  intro a b
  rw [mul_assoc (here (w a b)),p_eq a,l_eq b,Finset.mul_sum (a:=here (w a b)),Finset.sum_mul]
  apply Finset.sum_congr rfl;intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j _
  by_cases hi:i.val<=a.val <;> by_cases hj:j.val<=b.val <;>
   simp only [hi,hj,and_self,and_false,false_and,↓reduceIte,here,
    Polynomial.map_zero,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_natCast,
    map_natCast,mul_zero,zero_mul]
  push_cast;ring
 simp_rw [h1]
 trans (∑ i:Fin 4,∑ j:Fin 4,∑ a:Fin 4,∑ b:Fin 4,
  C l ^ j.val*C (e*h+p) ^ i.val*C e ^ (3-i.val) *
   here (if i.val<=a.val/\j.val<=b.val then
    ((a.val.choose i.val*b.val.choose j.val:ℕ):F[X]) *
     w a b*h ^ (a.val-i.val)*l ^ (b.val-j.val)
   else 0))
 ·calc (∑ a : Fin 4, ∑ b : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
         C l ^ j.val * C (e * h + p) ^ i.val * C e ^ (3 - i.val) *
           here (if i.val ≤ a.val ∧ j.val ≤ b.val then
             ((a.val.choose i.val * b.val.choose j.val : ℕ) : F[X]) *
               w a b * h ^ (a.val - i.val) * l ^ (b.val - j.val)
           else 0))
       = ∑ a : Fin 4, ∑ i : Fin 4, ∑ b : Fin 4, ∑ j : Fin 4,
         C l ^ j.val * C (e * h + p) ^ i.val * C e ^ (3 - i.val) *
           here (if i.val ≤ a.val ∧ j.val ≤ b.val then
             ((a.val.choose i.val * b.val.choose j.val : ℕ) : F[X]) *
               w a b * h ^ (a.val - i.val) * l ^ (b.val - j.val)
           else 0) := Finset.sum_congr rfl fun a _ => Finset.sum_comm
     _ = ∑ i : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ j : Fin 4,
         C l ^ j.val * C (e * h + p) ^ i.val * C e ^ (3 - i.val) *
           here (if i.val ≤ a.val ∧ j.val ≤ b.val then
             ((a.val.choose i.val * b.val.choose j.val : ℕ) : F[X]) *
               w a b * h ^ (a.val - i.val) * l ^ (b.val - j.val)
           else 0) := Finset.sum_comm
     _ = ∑ i : Fin 4, ∑ a : Fin 4, ∑ j : Fin 4, ∑ b : Fin 4,
         C l ^ j.val * C (e * h + p) ^ i.val * C e ^ (3 - i.val) *
           here (if i.val ≤ a.val ∧ j.val ≤ b.val then
             ((a.val.choose i.val * b.val.choose j.val : ℕ) : F[X]) *
               w a b * h ^ (a.val - i.val) * l ^ (b.val - j.val)
           else 0) := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
     _ = ∑ i : Fin 4, ∑ j : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
         C l ^ j.val * C (e * h + p) ^ i.val * C e ^ (3 - i.val) *
           here (if i.val ≤ a.val ∧ j.val ≤ b.val then
             ((a.val.choose i.val * b.val.choose j.val : ℕ) : F[X]) *
               w a b * h ^ (a.val - i.val) * l ^ (b.val - j.val)
           else 0) := Finset.sum_congr rfl fun i _ => Finset.sum_comm
 ·apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  simp only [here,map_add,map_mul,Polynomial.map_sum,Finset.mul_sum]
private theorem clearGrid44 [PerfectRing F 2] {R:Finset F} (f:Frame S 256 8192 h l p)
 (rt:Joint S R) (c:ℕ) (big:48*c < R.card) (de:S.e.natDegree<=c) (dp:p.natDegree<=c)
 (ind:Independent44 S.e (S.e*h+p) l)
 (w:Fin 4->Fin 4->F[X]) (dw : ∀ i j,(w i j).natDegree ≤ 45*c)
 (van:(∑ i,∑ j,w i j*h ^ i.val*S.U ^ j.val*(S.e ^ 256) ^ (3-j.val))=0) :
 ∀ i j,w i j=0:=by
 have dv:=allShift44 (loc44 w S.e p h l) ((loc44_deg dw de dp).trans_lt (by omega))
  (fun x hx => loc44_zero f van x (rt _ hx))
 rw [ident44 w f.high f.low] at dv
 have hz:=kill44 ind (shifted44 w h l) dv
 have step : ∀ d:ℕ,d ≤ 6->∀ i j:Fin 4,i.val+j.val=6-d->w i j=0:=by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
   intro hd i j hij
   have h0:=hz i j
   unfold shifted44 at h0
   have hkill : ∀ a b:Fin 4,(a,b) ≠ (i,j)->
    (if i.val<=a.val/\j.val<=b.val then
     ((a.val.choose i.val*b.val.choose j.val:ℕ):F[X]) *
      w a b*h ^ (a.val-i.val)*l ^ (b.val-j.val)
    else 0)=0:=by
    intro a b hne
    split_ifs with hle
    ·have hgt:i.val+j.val < a.val+b.val:=by
      by_contra! hge
      have ha:a=i:=Fin.ext (by omega)
      have hb:b=j:=Fin.ext (by omega)
      exact hne (by rw [ha,hb])
     have hwa:w a b=0:=ih (6-(a.val+b.val)) (by omega) (by omega) a b (by omega)
     rw [hwa];ring
    ·rfl
   have hsum:(∑ a:Fin 4,∑ b:Fin 4,
    if i.val<=a.val/\j.val<=b.val then
     ((a.val.choose i.val*b.val.choose j.val:ℕ):F[X]) *
      w a b*h ^ (a.val-i.val)*l ^ (b.val-j.val)
    else 0)=w i j:=by
    rw [Finset.sum_eq_single i]
    ·rw [Finset.sum_eq_single j]
     ·simp
     ·intro b _ hb;exact hkill i b (by simp [hb])
     ·intro h;exact absurd (Finset.mem_univ j) h
    ·intro a _ ha
     apply Finset.sum_eq_zero;intro b _
     exact hkill a b (by simp [ha])
    ·intro h;exact absurd (Finset.mem_univ i) h
   rw [hsum] at h0;exact h0
 intro i j;exact step (6-(i.val+j.val)) (by omega) i j (by omega)
theorem uBCD76_44 [PerfectRing F 2] {R:Finset F} (f:Frame S 256 8192 h l p)
 (rt:Joint S R) (dh:h.natDegree=8192)
 (ind:Independent44 S.e (S.e*h+p) l) :
 3840*R.card<=6291456+813*S.U.natDegree:=by
 let c:=S.U.natDegree / 256
 by_cases small:R.card<=48*c
 ·unfold c at small;omega
 have top:=f.top
 have de:S.e.natDegree<=c:=by unfold c;omega
 have dp:p.natDegree<=c:=by unfold c;omega
 have ax:=f.u4e dh (by decide) c (by omega)
 obtain ⟨_,_,pu,pv⟩:=f.pack le_rfl
 let B (z:Fin 4 × Fin 4 × Fin (45*c+1)):F[X]:=
  h ^ z.1.val*S.U ^ z.2.1.val*(S.e ^ 256) ^ (3-z.2.1.val)*X ^ z.2.2.val
 have pk (z):Packed S 3 (3*S.ℓ) (3*c+45*c) (B z):=by
  have p1:Packed S 3 0 (3*c) (h ^ z.1.val):=by
   have q:=(ax.1.pow (3-z.1.val)).mul (ax.2.pow z.1.val)
   have hz:z.1.val<=3:=by omega
   rw [one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    <- add_mul,Nat.sub_add_cancel hz] at q
   exact q
  have p2:Packed S 0 (3*S.ℓ) 0 (S.U ^ z.2.1.val*(S.e ^ 256) ^ (3-z.2.1.val)):=by
   have q:=(pu.pow z.2.1.val).mul (pv.pow (3-z.2.1.val))
   rw [mul_zero,mul_zero,zero_add,<- add_mul,show z.2.1.val+(3-z.2.1.val)=3 by omega,
    f.len] at q
   rw [f.len];exact q
  simpa only [B,add_zero,zero_add,<- mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
   (c':=3*c+45*c) (by omega)
 have deg (z):(B z).natDegree<=24576+3*S.U.natDegree+45*c:=by
  have d1:(h ^ z.1.val).natDegree<=24576:=by rw [natDegree_pow,dh];omega
  have d2:(S.U ^ z.2.1.val*(S.e ^ 256) ^ (3-z.2.1.val)).natDegree<=3*S.U.natDegree:=by
   apply natDegree_mul_le.trans
   rw [natDegree_pow,natDegree_pow,natDegree_pow]
   apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree<=S.U.natDegree by omega)) _).trans
   rw [<- add_mul,show z.2.1.val+(3-z.2.1.val)=3 by omega]
  unfold B
  rw [mul_assoc (h ^ z.1.val) (S.U ^ z.2.1.val)]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add d1 d2)) (by rw [natDegree_X_pow];omega))
 have good (w:Fin 4 × Fin 4 × Fin (45*c+1)->F) (nz:w ≠ 0) :
  (∑ z,C (w z)*B z) ≠ 0:=by
  intro hz
  let r (i j:Fin 4):F[X]:=row (fun t:Fin (45*c+1) => w (i,j,t))
  have van:(∑ i,∑ j,r i j*h ^ i.val*S.U ^ j.val*(S.e ^ 256) ^ (3-j.val))=0:=by
   rw [<- hz,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl;intro i _
   rw [Fintype.sum_prod_type]
   apply Finset.sum_congr rfl;intro j _
   unfold r row
   rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl;intro t _
   unfold B;ring
  have zr:=clearGrid44 f rt c (by omega) de dp ind r (fun _ _ => row_deg _) van
  apply nz;funext ⟨i,j,t⟩
  exact row_zero (fun t:Fin (45*c+1) => w (i,j,t)) (zr i j) t
 have cnt:(3*c+45*c+1)*15 < Fintype.card (Fin 4 × Fin 4 × Fin (45*c+1)):=by
  simp only [Fintype.card_prod,Fintype.card_fin];omega
 obtain ⟨Q,qn,qd,cut⟩:=interpolateWith S B 3 (3*S.ℓ) (3*c+45*c) 15 _ pk deg good
  (by rw [f.len];decide) cnt
 have bound:Cut S ((24576+3*S.U.natDegree+45*c) / 15):=⟨15,by decide,Q,qn,by omega,cut⟩
 have cc:=cut_card bound rt
 unfold c at cc;omega
private def udn256 (p:F[X]):Prop:=∃ q:F[X],p=q ^ 256
private theorem udn256.add {p q:F[X]} (hp:udn256 p) (hq:udn256 q):udn256 (p+q):=by
 obtain ⟨a,rfl⟩:=hp;obtain ⟨b,rfl⟩:=hq
 exact ⟨a+b,by rw [show (256:ℕ)=2 ^ 8 by decide,add_pow_char_pow _ _ 2]⟩
private theorem udn256.sub {p q:F[X]} (hp:udn256 p) (hq:udn256 q):udn256 (p-q):=by
 rw [sub_eq_add_neg,CharTwo.neg_eq];exact hp.add hq
private theorem udn256.mul {p q:F[X]} (hp:udn256 p) (hq:udn256 q):udn256 (p*q):=by
 obtain ⟨a,rfl⟩:=hp;obtain ⟨b,rfl⟩:=hq
 exact ⟨a*b,by rw [mul_pow]⟩
private theorem udn256_one:udn256 (1:F[X]):=⟨1,by simp⟩
private theorem uCOC_256_gen {ι : Type} [Fintype ι] (w P : ι->F[X])
 (pw : ∀ j,udn256 (w j)) (nn : ∀ j,P j ≠ 0)
 (sep:Function.Injective (fun j => (P j).natDegree % 256))
 (eq:(∑ j,w j*P j)=0) : ∀ j,w j=0:=by
 by_contra h
 push Not at h
 let S:=Finset.univ.filter (fun j => w j ≠ 0)
 have hne:S.Nonempty:=by
  obtain ⟨j,hj⟩:=h;exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
 obtain ⟨m,hm,hmax⟩:=S.exists_max_image (fun j => (w j*P j).natDegree) hne
 have wm:w m ≠ 0:=(Finset.mem_filter.mp hm).2
 have dm : ∀ j ∈ S,j ≠ m->(w j*P j).natDegree < (w m*P m).natDegree:=by
  intro j hj hjm
  have wj:w j ≠ 0:=(Finset.mem_filter.mp hj).2
  have hle:=hmax j hj
  apply lt_of_le_of_ne hle
  intro heq
  obtain ⟨qm,hqm⟩:=pw m;obtain ⟨qj,hqj⟩:=pw j
  have d1:(w m*P m).natDegree=256*qm.natDegree+(P m).natDegree:=by
   rw [natDegree_mul wm (nn m),hqm,natDegree_pow]
  have d2:(w j*P j).natDegree=256*qj.natDegree+(P j).natDegree:=by
   rw [natDegree_mul wj (nn j),hqj,natDegree_pow]
  have hmod:(P j).natDegree % 256=(P m).natDegree % 256:=by omega
  exact hjm (sep hmod)
 have hsum:(∑ j ∈ S,w j*P j)=0:=by
  rw [<- eq]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro j _ hj;simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,not_not] at hj
  rw [hj,zero_mul]
 have hsplit:w m*P m + ∑ j ∈ S.erase m,w j*P j=0:=by
  rw [Finset.add_sum_erase S (fun j => w j*P j) hm];exact hsum
 have hnz:w m*P m ≠ 0:=mul_ne_zero wm (nn m)
 by_cases hpos:0 < (w m*P m).natDegree
 ·have hlt:(∑ j ∈ S.erase m,w j*P j).natDegree < (w m*P m).natDegree:=by
   have hle:(∑ j ∈ S.erase m,w j*P j).natDegree<=(w m*P m).natDegree-1:=by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    have hjm:=Finset.mem_erase.mp hj
    have:=dm j hjm.2 hjm.1;omega
   omega
  have hdeg:=natDegree_add_eq_left_of_natDegree_lt hlt
  rw [hsplit,natDegree_zero] at hdeg;omega
 ·have hzero : ∑ j ∈ S.erase m,w j*P j=0:=by
   apply Finset.sum_eq_zero;intro j hj
   have hjm:=Finset.mem_erase.mp hj
   have:=dm j hjm.2 hjm.1;omega
  rw [hzero,add_zero] at hsplit;exact hnz hsplit
private def A44 (E L T V W a b d1 g1:F[X]) (i:Fin 16):F[X]:=
 let P:=V+(a*L+b*T)*E
 let Q:=W+(d1*L+g1*T)*E ^ 2
 match i.val with
 | 0 => E ^ 3
 | 1 => L*E ^ 3
 | 2 => T*E ^ 3
 | 3 => L*T*E ^ 3
 | 4 => P*E ^ 2
 | 5 => L*P*E ^ 2
 | 6 => T*P*E ^ 2
 | 7 => L*T*P*E ^ 2
 | 8 => Q*E
 | 9 => L*Q*E
 | 10 => T*Q*E
 | 11 => L*T*Q*E
 | 12 => P*Q
 | 13 => L*(P*Q)
 | 14 => T*(P*Q)
 | 15 => L*T*(P*Q)
 | _ => 0
private def B44 (E L T N V W a b d1 g1 j m n:F[X]) (i:Fin 16):F[X]:=
 match i.val with
 | 0 => E ^ 3
 | 1 => E ^ 3*L
 | 2 => E ^ 3*T
 | 3 => E ^ 3*L*T
 | 4 => E ^ 2*V
 | 5 => E ^ 2*L*V
 | 6 => E ^ 2*T*V+E ^ 3*N*b
 | 7 => E ^ 2*L*T*V+(E ^ 3*L*N*b+E ^ 3*N*a)
 | 8 => E*W
 | 9 => E*L*W
 | 10 => E*T*W+E ^ 3*N*g1
 | 11 => E*L*T*W+(E ^ 3*L*N*g1+E ^ 3*N*d1)
 | 12 => V*W+E ^ 3*N*b*g1
 | 13 => L*V*W+(E ^ 3*L*N*b*g1+E ^ 3*N*a*g1+E ^ 3*N*b*d1)
 | 14 => T*V*W+(E*N*W*b+E ^ 2*N*V*g1+E ^ 3*N*T*b*g1+E ^ 3*N*a*d1+E ^ 3*N*b*g1*m)
 | 15 => L*T*V*W+(E*L*N*W*b+E*N*W*a+E ^ 2*L*N*V*g1+E ^ 2*N*V*d1+E ^ 3*L*N*T*b*g1+E ^ 3*L*N*a*d1+E ^ 3*L*N*b*g1*m+E ^ 3*N*T*a*g1+E ^ 3*N*T*b*d1+E ^ 3*N*a*d1*j+E ^ 3*N*a*g1*m+E ^ 3*N*b*d1*m+E ^ 3*N*b*g1*n)
 | _ => 0
private def M44_r0 (a b d1 g1 j k m n t:F[X]) (c:ℕ):F[X]:=
 match c with
 | 0 => 1
 | _ => 0
private def M44_r1 (a b d1 g1 j k m n t:F[X]) (c:ℕ):F[X]:=
 match c with
 | 1 => 1
 | _ => 0
private def M44_r2 (a b d1 g1 j k m n t:F[X]) (c:ℕ):F[X]:=
 match c with
 | 2 => 1
 | _ => 0
private def M44_r3 (a b d1 g1 j k m n t:F[X]) (c:ℕ):F[X]:=
 match c with
 | 3 => 1
 | _ => 0
private def M44_r4 (a b d1 g1 j k m n t:F[X]) (c:ℕ):F[X]:=
 match c with
 | 1 => a
 | 2 => b
 | 4 => 1
 | _ => 0
private def M44_r5 (a b d1 g1 j k m n t:F[X]) (c:ℕ):F[X]:=
 match c with
 | 0 => a*k
 | 1 => a*j
 | 2 => a
 | 3 => b
 | 5 => 1
 | _ => 0
private def M44_r6 (a b d1 g1 j k m n t:F[X]) (c:ℕ):F[X]:=
 match c with
 | 0 => b*t
 | 1 => b*n
 | 2 => b*m
 | 3 => a
 | 6 => 1
 | _ => 0
private def M44_r7 (a b d1 g1 j k m n t:F[X]) (c:ℕ):F[X]:=
 match c with
 | 0 => a*t+b*k*n
 | 1 => a*n+b*j*n+b*t
 | 2 => a*k+a*m+b*n
 | 3 => a*j+b*m
 | 7 => 1
 | _ => 0
private def M44_r8 (a b d1 g1 j k m n t:F[X]) (c:ℕ):F[X]:=
 match c with
 | 1 => d1
 | 2 => g1
 | 8 => 1
 | _ => 0
private def M44_r9 (a b d1 g1 j k m n t:F[X]) (c:ℕ):F[X]:=
 match c with
 | 0 => d1*k
 | 1 => d1*j
 | 2 => d1
 | 3 => g1
 | 9 => 1
 | _ => 0
private def M44_r10 (a b d1 g1 j k m n t:F[X]) (c:ℕ):F[X]:=
 match c with
 | 0 => g1*t
 | 1 => g1*n
 | 2 => g1*m
 | 3 => d1
 | 10 => 1
 | _ => 0
private def M44_r11 (a b d1 g1 j k m n t:F[X]) (c:ℕ):F[X]:=
 match c with
 | 0 => d1*t+g1*k*n
 | 1 => d1*n+g1*j*n+g1*t
 | 2 => d1*k+d1*m+g1*n
 | 3 => d1*j+g1*m
 | 11 => 1
 | _ => 0
private def M44_r12 (a b d1 g1 j k m n t:F[X]) (c:ℕ):F[X]:=
 match c with
 | 0 => a*d1*k+b*g1*t
 | 1 => a*d1*j+b*g1*n
 | 2 => a*d1+b*g1*m
 | 3 => a*g1+b*d1
 | 5 => d1
 | 6 => g1
 | 9 => a
 | 10 => b
 | 12 => 1
 | _ => 0
private def M44_r13 (a b d1 g1 j k m n t:F[X]) (c:ℕ):F[X]:=
 match c with
 | 0 => a*d1*j*k+a*g1*t+b*d1*t+b*g1*k*n
 | 1 => a*d1*j ^ 2+a*d1*k+a*g1*n+b*d1*n+b*g1*j*n+b*g1*t
 | 2 => a*d1*j+a*g1*k+a*g1*m+b*d1*k+b*d1*m+b*g1*n
 | 3 => a*d1+a*g1*j+b*d1*j+b*g1*m
 | 4 => d1*k
 | 5 => d1*j
 | 6 => d1
 | 7 => g1
 | 8 => a*k
 | 9 => a*j
 | 10 => a
 | 11 => b
 | 13 => 1
 | _ => 0
private def M44_r14 (a b d1 g1 j k m n t:F[X]) (c:ℕ):F[X]:=
 match c with
 | 0 => a*d1*t+a*g1*k*n+b*d1*k*n+b*g1*m*t
 | 1 => a*d1*n+a*g1*j*n+a*g1*t+b*d1*j*n+b*d1*t+b*g1*m*n
 | 2 => a*d1*k+a*d1*m+a*g1*n+b*d1*n+b*g1*m ^ 2+b*g1*t
 | 3 => a*d1*j+a*g1*m+b*d1*m+b*g1*n
 | 4 => g1*t
 | 5 => g1*n
 | 6 => g1*m
 | 7 => d1
 | 8 => b*t
 | 9 => b*n
 | 10 => b*m
 | 11 => a
 | 14 => 1
 | _ => 0
private def M44_r15 (a b d1 g1 j k m n t:F[X]) (c:ℕ):F[X]:=
 match c with
 | 0 => a*d1*j*t+a*d1*k*n+a*g1*j*k*n+a*g1*k*t+a*g1*m*t+b*d1*j*k*n+b*d1*k*t+b*d1*m*t+b*g1*k*m*n+b*g1*n*t
 | 1 => a*d1*t+a*g1*j*t+a*g1*j ^ 2*n+a*g1*k*n+a*g1*m*n+b*d1*j*t+b*d1*j ^ 2*n+b*d1*k*n+b*d1*m*n+b*g1*j*m*n+b*g1*m*t+b*g1*n ^ 2
 | 2 => a*d1*j*k+a*d1*j*m+a*d1*n+a*g1*j*n+a*g1*k*m+a*g1*m ^ 2+a*g1*t+b*d1*j*n+b*d1*k*m+b*d1*m ^ 2+b*d1*t+b*g1*k*n
 | 3 => a*d1*j ^ 2+a*d1*k+a*d1*m+a*g1*j*m+a*g1*n+b*d1*j*m+b*d1*n+b*g1*j*n+b*g1*m ^ 2+b*g1*t
 | 4 => d1*t+g1*k*n
 | 5 => d1*n+g1*j*n+g1*t
 | 6 => d1*k+d1*m+g1*n
 | 7 => d1*j+g1*m
 | 8 => a*t+b*k*n
 | 9 => a*n+b*j*n+b*t
 | 10 => a*k+a*m+b*n
 | 11 => a*j+b*m
 | 15 => 1
 | _ => 0
private def M44 (a b d1 g1 j k m n t:F[X]) (i c:Fin 16):F[X]:=
 match i.val with
 | 0 => M44_r0 a b d1 g1 j k m n t c.val
 | 1 => M44_r1 a b d1 g1 j k m n t c.val
 | 2 => M44_r2 a b d1 g1 j k m n t c.val
 | 3 => M44_r3 a b d1 g1 j k m n t c.val
 | 4 => M44_r4 a b d1 g1 j k m n t c.val
 | 5 => M44_r5 a b d1 g1 j k m n t c.val
 | 6 => M44_r6 a b d1 g1 j k m n t c.val
 | 7 => M44_r7 a b d1 g1 j k m n t c.val
 | 8 => M44_r8 a b d1 g1 j k m n t c.val
 | 9 => M44_r9 a b d1 g1 j k m n t c.val
 | 10 => M44_r10 a b d1 g1 j k m n t c.val
 | 11 => M44_r11 a b d1 g1 j k m n t c.val
 | 12 => M44_r12 a b d1 g1 j k m n t c.val
 | 13 => M44_r13 a b d1 g1 j k m n t c.val
 | 14 => M44_r14 a b d1 g1 j k m n t c.val
 | 15 => M44_r15 a b d1 g1 j k m n t c.val
 | _ => 0
private theorem M44_diag (a b d1 g1 j k m n t:F[X]) (i:Fin 16) :
 M44 a b d1 g1 j k m n t i i=1:=by
 rcases i with ⟨iv,hiv⟩
 match iv,hiv with
 | 0,_ | 1,_ | 2,_ | 3,_ | 4,_ | 5,_ | 6,_ | 7,_
 | 8,_ | 9,_ | 10,_ | 11,_ | 12,_ | 13,_ | 14,_ | 15,_ => rfl
 | _+16,h => exact absurd h (by omega)
private theorem M44_r0_up (a b d1 g1 j k m n t:F[X]) (c:ℕ) (h:0 < c):M44_r0 a b d1 g1 j k m n t c=0:=by
 unfold M44_r0;split <;> first | rfl | omega
private theorem M44_r1_up (a b d1 g1 j k m n t:F[X]) (c:ℕ) (h:1 < c):M44_r1 a b d1 g1 j k m n t c=0:=by
 unfold M44_r1;split <;> first | rfl | omega
private theorem M44_r2_up (a b d1 g1 j k m n t:F[X]) (c:ℕ) (h:2 < c):M44_r2 a b d1 g1 j k m n t c=0:=by
 unfold M44_r2;split <;> first | rfl | omega
private theorem M44_r3_up (a b d1 g1 j k m n t:F[X]) (c:ℕ) (h:3 < c):M44_r3 a b d1 g1 j k m n t c=0:=by
 unfold M44_r3;split <;> first | rfl | omega
private theorem M44_r4_up (a b d1 g1 j k m n t:F[X]) (c:ℕ) (h:4 < c):M44_r4 a b d1 g1 j k m n t c=0:=by
 unfold M44_r4;split <;> first | rfl | omega
private theorem M44_r5_up (a b d1 g1 j k m n t:F[X]) (c:ℕ) (h:5 < c):M44_r5 a b d1 g1 j k m n t c=0:=by
 unfold M44_r5;split <;> first | rfl | omega
private theorem M44_r6_up (a b d1 g1 j k m n t:F[X]) (c:ℕ) (h:6 < c):M44_r6 a b d1 g1 j k m n t c=0:=by
 unfold M44_r6;split <;> first | rfl | omega
private theorem M44_r7_up (a b d1 g1 j k m n t:F[X]) (c:ℕ) (h:7 < c):M44_r7 a b d1 g1 j k m n t c=0:=by
 unfold M44_r7;split <;> first | rfl | omega
private theorem M44_r8_up (a b d1 g1 j k m n t:F[X]) (c:ℕ) (h:8 < c):M44_r8 a b d1 g1 j k m n t c=0:=by
 unfold M44_r8;split <;> first | rfl | omega
private theorem M44_r9_up (a b d1 g1 j k m n t:F[X]) (c:ℕ) (h:9 < c):M44_r9 a b d1 g1 j k m n t c=0:=by
 unfold M44_r9;split <;> first | rfl | omega
private theorem M44_r10_up (a b d1 g1 j k m n t:F[X]) (c:ℕ) (h:10 < c):M44_r10 a b d1 g1 j k m n t c=0:=by
 unfold M44_r10;split <;> first | rfl | omega
private theorem M44_r11_up (a b d1 g1 j k m n t:F[X]) (c:ℕ) (h:11 < c):M44_r11 a b d1 g1 j k m n t c=0:=by
 unfold M44_r11;split <;> first | rfl | omega
private theorem M44_r12_up (a b d1 g1 j k m n t:F[X]) (c:ℕ) (h:12 < c):M44_r12 a b d1 g1 j k m n t c=0:=by
 unfold M44_r12;split <;> first | rfl | omega
private theorem M44_r13_up (a b d1 g1 j k m n t:F[X]) (c:ℕ) (h:13 < c):M44_r13 a b d1 g1 j k m n t c=0:=by
 unfold M44_r13;split <;> first | rfl | omega
private theorem M44_r14_up (a b d1 g1 j k m n t:F[X]) (c:ℕ) (h:14 < c):M44_r14 a b d1 g1 j k m n t c=0:=by
 unfold M44_r14;split <;> first | rfl | omega
private theorem M44_r15_up (a b d1 g1 j k m n t:F[X]) (c:ℕ) (h:15 < c):M44_r15 a b d1 g1 j k m n t c=0:=by
 unfold M44_r15;split <;> first | rfl | omega
private theorem M44_upper (a b d1 g1 j k m n t:F[X]) (i c:Fin 16) (h:i.val < c.val) :
 M44 a b d1 g1 j k m n t i c=0:=by
 rcases i with ⟨iv,hiv⟩;dsimp only at h
 match iv,hiv with
 | 0,_ => exact M44_r0_up a b d1 g1 j k m n t c.val h
 | 1,_ => exact M44_r1_up a b d1 g1 j k m n t c.val h
 | 2,_ => exact M44_r2_up a b d1 g1 j k m n t c.val h
 | 3,_ => exact M44_r3_up a b d1 g1 j k m n t c.val h
 | 4,_ => exact M44_r4_up a b d1 g1 j k m n t c.val h
 | 5,_ => exact M44_r5_up a b d1 g1 j k m n t c.val h
 | 6,_ => exact M44_r6_up a b d1 g1 j k m n t c.val h
 | 7,_ => exact M44_r7_up a b d1 g1 j k m n t c.val h
 | 8,_ => exact M44_r8_up a b d1 g1 j k m n t c.val h
 | 9,_ => exact M44_r9_up a b d1 g1 j k m n t c.val h
 | 10,_ => exact M44_r10_up a b d1 g1 j k m n t c.val h
 | 11,_ => exact M44_r11_up a b d1 g1 j k m n t c.val h
 | 12,_ => exact M44_r12_up a b d1 g1 j k m n t c.val h
 | 13,_ => exact M44_r13_up a b d1 g1 j k m n t c.val h
 | 14,_ => exact M44_r14_up a b d1 g1 j k m n t c.val h
 | 15,_ => exact M44_r15_up a b d1 g1 j k m n t c.val h
 | _+16,h' => exact absurd h' (by omega)
private theorem g44_hL3 {L T N j k m n t:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L+t) :
 L ^ 3=L*T+L*j ^ 2+L*k+T*j+j*k:=by
 have h2:(2:F[X])=0:=CharTwo.two_eq_zero
 linear_combination (L+j)*ll
private theorem g44_hL2T {L T N j k m n t:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L+t) :
 L ^ 2*T=L*T*j+L*n+N+T*k+T*m+t:=by
 have h2:(2:F[X])=0:=CharTwo.two_eq_zero
 linear_combination (T)*ll+(1)*tt
private theorem g44_hLT2 {L T N j k m n t:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L+t) :
 L*T ^ 2=L*N+L*T*m+L*j*n+L*t+T*n+k*n:=by
 have h2:(2:F[X])=0:=CharTwo.two_eq_zero
 linear_combination (n)*ll+(L)*tt
private theorem g44_hT3 {L T N j k m n t:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L+t) :
 T ^ 3=L*T*n+L*m*n+N*T+N*m+T*m ^ 2+T*t+m*t:=by
 have h2:(2:F[X])=0:=CharTwo.two_eq_zero
 linear_combination (T+m)*tt
private theorem g44_hL3T {L T N j k m n t:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L+t) :
 L ^ 3*T=L*N+L*T*j ^ 2+L*T*k+L*T*m+L*t+N*j+T*j*k+T*j*m+T*n+j*t+k*n:=by
 have h2:(2:F[X])=0:=CharTwo.two_eq_zero
 linear_combination (L*T+T*j+n)*ll+(L+j)*tt+(L*j*n)*h2
private theorem g44_hL2T2 {L T N j k m n t:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L+t) :
 L ^ 2*T ^ 2=L*N*j+L*T*j*m+L*T*n+L*j ^ 2*n+L*j*t+L*k*n+L*m*n+N*T+N*k+N*m+T*j*n+T*k*m+T*m ^ 2+T*t+j*k*n+k*t+m*t:=by
 have h2:(2:F[X])=0:=CharTwo.two_eq_zero
 linear_combination (T ^ 2+j*n)*ll+(L*j+T+k+m)*tt
private theorem g44_hLT3 {L T N j k m n t:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L+t) :
 L*T ^ 3=L*N*T+L*N*m+L*T*j*n+L*T*m ^ 2+L*T*t+L*j*m*n+L*m*t+L*n ^ 2+N*n+T*k*n+k*m*n+n*t:=by
 have h2:(2:F[X])=0:=CharTwo.two_eq_zero
 linear_combination (T*n+m*n)*ll+(L*T+L*m+n)*tt+(T*m*n)*h2
private theorem M44_udn_0 {a b d1 g1 j k m n t:F[X]}
 (pa:udn256 a) (pb:udn256 b) (pd1:udn256 d1) (pg1:udn256 g1)
 (pj:udn256 j) (pk:udn256 k) (pm:udn256 m) (pn:udn256 n) (pt:udn256 t)
 (c:Fin 16):udn256 (M44 a b d1 g1 j k m n t 0 c):=by
 have pj2:udn256 (j ^ 2):=by rw [pow_two];exact pj.mul pj
 have pm2:udn256 (m ^ 2):=by rw [pow_two];exact pm.mul pm
 have pn2:udn256 (n ^ 2):=by rw [pow_two];exact pn.mul pn
 rcases c with ⟨cv,hcv⟩
 match cv,hcv with
 | 0,_ => exact udn256_one
 | 1,_ => exact ⟨0,by simp [M44,M44_r0]⟩
 | 2,_ => exact ⟨0,by simp [M44,M44_r0]⟩
 | 3,_ => exact ⟨0,by simp [M44,M44_r0]⟩
 | 4,_ => exact ⟨0,by simp [M44,M44_r0]⟩
 | 5,_ => exact ⟨0,by simp [M44,M44_r0]⟩
 | 6,_ => exact ⟨0,by simp [M44,M44_r0]⟩
 | 7,_ => exact ⟨0,by simp [M44,M44_r0]⟩
 | 8,_ => exact ⟨0,by simp [M44,M44_r0]⟩
 | 9,_ => exact ⟨0,by simp [M44,M44_r0]⟩
 | 10,_ => exact ⟨0,by simp [M44,M44_r0]⟩
 | 11,_ => exact ⟨0,by simp [M44,M44_r0]⟩
 | 12,_ => exact ⟨0,by simp [M44,M44_r0]⟩
 | 13,_ => exact ⟨0,by simp [M44,M44_r0]⟩
 | 14,_ => exact ⟨0,by simp [M44,M44_r0]⟩
 | 15,_ => exact ⟨0,by simp [M44,M44_r0]⟩
 | _+16,h => exact absurd h (by omega)
private theorem M44_udn_1 {a b d1 g1 j k m n t:F[X]}
 (pa:udn256 a) (pb:udn256 b) (pd1:udn256 d1) (pg1:udn256 g1)
 (pj:udn256 j) (pk:udn256 k) (pm:udn256 m) (pn:udn256 n) (pt:udn256 t)
 (c:Fin 16):udn256 (M44 a b d1 g1 j k m n t 1 c):=by
 have pj2:udn256 (j ^ 2):=by rw [pow_two];exact pj.mul pj
 have pm2:udn256 (m ^ 2):=by rw [pow_two];exact pm.mul pm
 have pn2:udn256 (n ^ 2):=by rw [pow_two];exact pn.mul pn
 rcases c with ⟨cv,hcv⟩
 match cv,hcv with
 | 0,_ => exact ⟨0,by simp [M44,M44_r1]⟩
 | 1,_ => exact udn256_one
 | 2,_ => exact ⟨0,by simp [M44,M44_r1]⟩
 | 3,_ => exact ⟨0,by simp [M44,M44_r1]⟩
 | 4,_ => exact ⟨0,by simp [M44,M44_r1]⟩
 | 5,_ => exact ⟨0,by simp [M44,M44_r1]⟩
 | 6,_ => exact ⟨0,by simp [M44,M44_r1]⟩
 | 7,_ => exact ⟨0,by simp [M44,M44_r1]⟩
 | 8,_ => exact ⟨0,by simp [M44,M44_r1]⟩
 | 9,_ => exact ⟨0,by simp [M44,M44_r1]⟩
 | 10,_ => exact ⟨0,by simp [M44,M44_r1]⟩
 | 11,_ => exact ⟨0,by simp [M44,M44_r1]⟩
 | 12,_ => exact ⟨0,by simp [M44,M44_r1]⟩
 | 13,_ => exact ⟨0,by simp [M44,M44_r1]⟩
 | 14,_ => exact ⟨0,by simp [M44,M44_r1]⟩
 | 15,_ => exact ⟨0,by simp [M44,M44_r1]⟩
 | _+16,h => exact absurd h (by omega)
private theorem M44_udn_2 {a b d1 g1 j k m n t:F[X]}
 (pa:udn256 a) (pb:udn256 b) (pd1:udn256 d1) (pg1:udn256 g1)
 (pj:udn256 j) (pk:udn256 k) (pm:udn256 m) (pn:udn256 n) (pt:udn256 t)
 (c:Fin 16):udn256 (M44 a b d1 g1 j k m n t 2 c):=by
 have pj2:udn256 (j ^ 2):=by rw [pow_two];exact pj.mul pj
 have pm2:udn256 (m ^ 2):=by rw [pow_two];exact pm.mul pm
 have pn2:udn256 (n ^ 2):=by rw [pow_two];exact pn.mul pn
 rcases c with ⟨cv,hcv⟩
 match cv,hcv with
 | 0,_ => exact ⟨0,by simp [M44,M44_r2]⟩
 | 1,_ => exact ⟨0,by simp [M44,M44_r2]⟩
 | 2,_ => exact udn256_one
 | 3,_ => exact ⟨0,by simp [M44,M44_r2]⟩
 | 4,_ => exact ⟨0,by simp [M44,M44_r2]⟩
 | 5,_ => exact ⟨0,by simp [M44,M44_r2]⟩
 | 6,_ => exact ⟨0,by simp [M44,M44_r2]⟩
 | 7,_ => exact ⟨0,by simp [M44,M44_r2]⟩
 | 8,_ => exact ⟨0,by simp [M44,M44_r2]⟩
 | 9,_ => exact ⟨0,by simp [M44,M44_r2]⟩
 | 10,_ => exact ⟨0,by simp [M44,M44_r2]⟩
 | 11,_ => exact ⟨0,by simp [M44,M44_r2]⟩
 | 12,_ => exact ⟨0,by simp [M44,M44_r2]⟩
 | 13,_ => exact ⟨0,by simp [M44,M44_r2]⟩
 | 14,_ => exact ⟨0,by simp [M44,M44_r2]⟩
 | 15,_ => exact ⟨0,by simp [M44,M44_r2]⟩
 | _+16,h => exact absurd h (by omega)
private theorem M44_udn_3 {a b d1 g1 j k m n t:F[X]}
 (pa:udn256 a) (pb:udn256 b) (pd1:udn256 d1) (pg1:udn256 g1)
 (pj:udn256 j) (pk:udn256 k) (pm:udn256 m) (pn:udn256 n) (pt:udn256 t)
 (c:Fin 16):udn256 (M44 a b d1 g1 j k m n t 3 c):=by
 have pj2:udn256 (j ^ 2):=by rw [pow_two];exact pj.mul pj
 have pm2:udn256 (m ^ 2):=by rw [pow_two];exact pm.mul pm
 have pn2:udn256 (n ^ 2):=by rw [pow_two];exact pn.mul pn
 rcases c with ⟨cv,hcv⟩
 match cv,hcv with
 | 0,_ => exact ⟨0,by simp [M44,M44_r3]⟩
 | 1,_ => exact ⟨0,by simp [M44,M44_r3]⟩
 | 2,_ => exact ⟨0,by simp [M44,M44_r3]⟩
 | 3,_ => exact udn256_one
 | 4,_ => exact ⟨0,by simp [M44,M44_r3]⟩
 | 5,_ => exact ⟨0,by simp [M44,M44_r3]⟩
 | 6,_ => exact ⟨0,by simp [M44,M44_r3]⟩
 | 7,_ => exact ⟨0,by simp [M44,M44_r3]⟩
 | 8,_ => exact ⟨0,by simp [M44,M44_r3]⟩
 | 9,_ => exact ⟨0,by simp [M44,M44_r3]⟩
 | 10,_ => exact ⟨0,by simp [M44,M44_r3]⟩
 | 11,_ => exact ⟨0,by simp [M44,M44_r3]⟩
 | 12,_ => exact ⟨0,by simp [M44,M44_r3]⟩
 | 13,_ => exact ⟨0,by simp [M44,M44_r3]⟩
 | 14,_ => exact ⟨0,by simp [M44,M44_r3]⟩
 | 15,_ => exact ⟨0,by simp [M44,M44_r3]⟩
 | _+16,h => exact absurd h (by omega)
private theorem M44_udn_4 {a b d1 g1 j k m n t:F[X]}
 (pa:udn256 a) (pb:udn256 b) (pd1:udn256 d1) (pg1:udn256 g1)
 (pj:udn256 j) (pk:udn256 k) (pm:udn256 m) (pn:udn256 n) (pt:udn256 t)
 (c:Fin 16):udn256 (M44 a b d1 g1 j k m n t 4 c):=by
 have pj2:udn256 (j ^ 2):=by rw [pow_two];exact pj.mul pj
 have pm2:udn256 (m ^ 2):=by rw [pow_two];exact pm.mul pm
 have pn2:udn256 (n ^ 2):=by rw [pow_two];exact pn.mul pn
 rcases c with ⟨cv,hcv⟩
 match cv,hcv with
 | 0,_ => exact ⟨0,by simp [M44,M44_r4]⟩
 | 1,_ => exact pa
 | 2,_ => exact pb
 | 3,_ => exact ⟨0,by simp [M44,M44_r4]⟩
 | 4,_ => exact udn256_one
 | 5,_ => exact ⟨0,by simp [M44,M44_r4]⟩
 | 6,_ => exact ⟨0,by simp [M44,M44_r4]⟩
 | 7,_ => exact ⟨0,by simp [M44,M44_r4]⟩
 | 8,_ => exact ⟨0,by simp [M44,M44_r4]⟩
 | 9,_ => exact ⟨0,by simp [M44,M44_r4]⟩
 | 10,_ => exact ⟨0,by simp [M44,M44_r4]⟩
 | 11,_ => exact ⟨0,by simp [M44,M44_r4]⟩
 | 12,_ => exact ⟨0,by simp [M44,M44_r4]⟩
 | 13,_ => exact ⟨0,by simp [M44,M44_r4]⟩
 | 14,_ => exact ⟨0,by simp [M44,M44_r4]⟩
 | 15,_ => exact ⟨0,by simp [M44,M44_r4]⟩
 | _+16,h => exact absurd h (by omega)
private theorem M44_udn_5 {a b d1 g1 j k m n t:F[X]}
 (pa:udn256 a) (pb:udn256 b) (pd1:udn256 d1) (pg1:udn256 g1)
 (pj:udn256 j) (pk:udn256 k) (pm:udn256 m) (pn:udn256 n) (pt:udn256 t)
 (c:Fin 16):udn256 (M44 a b d1 g1 j k m n t 5 c):=by
 have pj2:udn256 (j ^ 2):=by rw [pow_two];exact pj.mul pj
 have pm2:udn256 (m ^ 2):=by rw [pow_two];exact pm.mul pm
 have pn2:udn256 (n ^ 2):=by rw [pow_two];exact pn.mul pn
 rcases c with ⟨cv,hcv⟩
 match cv,hcv with
 | 0,_ => exact (pa.mul pk)
 | 1,_ => exact (pa.mul pj)
 | 2,_ => exact pa
 | 3,_ => exact pb
 | 4,_ => exact ⟨0,by simp [M44,M44_r5]⟩
 | 5,_ => exact udn256_one
 | 6,_ => exact ⟨0,by simp [M44,M44_r5]⟩
 | 7,_ => exact ⟨0,by simp [M44,M44_r5]⟩
 | 8,_ => exact ⟨0,by simp [M44,M44_r5]⟩
 | 9,_ => exact ⟨0,by simp [M44,M44_r5]⟩
 | 10,_ => exact ⟨0,by simp [M44,M44_r5]⟩
 | 11,_ => exact ⟨0,by simp [M44,M44_r5]⟩
 | 12,_ => exact ⟨0,by simp [M44,M44_r5]⟩
 | 13,_ => exact ⟨0,by simp [M44,M44_r5]⟩
 | 14,_ => exact ⟨0,by simp [M44,M44_r5]⟩
 | 15,_ => exact ⟨0,by simp [M44,M44_r5]⟩
 | _+16,h => exact absurd h (by omega)
private theorem M44_udn_6 {a b d1 g1 j k m n t:F[X]}
 (pa:udn256 a) (pb:udn256 b) (pd1:udn256 d1) (pg1:udn256 g1)
 (pj:udn256 j) (pk:udn256 k) (pm:udn256 m) (pn:udn256 n) (pt:udn256 t)
 (c:Fin 16):udn256 (M44 a b d1 g1 j k m n t 6 c):=by
 have pj2:udn256 (j ^ 2):=by rw [pow_two];exact pj.mul pj
 have pm2:udn256 (m ^ 2):=by rw [pow_two];exact pm.mul pm
 have pn2:udn256 (n ^ 2):=by rw [pow_two];exact pn.mul pn
 rcases c with ⟨cv,hcv⟩
 match cv,hcv with
 | 0,_ => exact (pb.mul pt)
 | 1,_ => exact (pb.mul pn)
 | 2,_ => exact (pb.mul pm)
 | 3,_ => exact pa
 | 4,_ => exact ⟨0,by simp [M44,M44_r6]⟩
 | 5,_ => exact ⟨0,by simp [M44,M44_r6]⟩
 | 6,_ => exact udn256_one
 | 7,_ => exact ⟨0,by simp [M44,M44_r6]⟩
 | 8,_ => exact ⟨0,by simp [M44,M44_r6]⟩
 | 9,_ => exact ⟨0,by simp [M44,M44_r6]⟩
 | 10,_ => exact ⟨0,by simp [M44,M44_r6]⟩
 | 11,_ => exact ⟨0,by simp [M44,M44_r6]⟩
 | 12,_ => exact ⟨0,by simp [M44,M44_r6]⟩
 | 13,_ => exact ⟨0,by simp [M44,M44_r6]⟩
 | 14,_ => exact ⟨0,by simp [M44,M44_r6]⟩
 | 15,_ => exact ⟨0,by simp [M44,M44_r6]⟩
 | _+16,h => exact absurd h (by omega)
private theorem M44_udn_7 {a b d1 g1 j k m n t:F[X]}
 (pa:udn256 a) (pb:udn256 b) (pd1:udn256 d1) (pg1:udn256 g1)
 (pj:udn256 j) (pk:udn256 k) (pm:udn256 m) (pn:udn256 n) (pt:udn256 t)
 (c:Fin 16):udn256 (M44 a b d1 g1 j k m n t 7 c):=by
 have pj2:udn256 (j ^ 2):=by rw [pow_two];exact pj.mul pj
 have pm2:udn256 (m ^ 2):=by rw [pow_two];exact pm.mul pm
 have pn2:udn256 (n ^ 2):=by rw [pow_two];exact pn.mul pn
 rcases c with ⟨cv,hcv⟩
 match cv,hcv with
 | 0,_ => exact ((pa.mul pt).add ((pb.mul pk).mul pn))
 | 1,_ => exact (((pa.mul pn).add ((pb.mul pj).mul pn)).add (pb.mul pt))
 | 2,_ => exact (((pa.mul pk).add (pa.mul pm)).add (pb.mul pn))
 | 3,_ => exact ((pa.mul pj).add (pb.mul pm))
 | 4,_ => exact ⟨0,by simp [M44,M44_r7]⟩
 | 5,_ => exact ⟨0,by simp [M44,M44_r7]⟩
 | 6,_ => exact ⟨0,by simp [M44,M44_r7]⟩
 | 7,_ => exact udn256_one
 | 8,_ => exact ⟨0,by simp [M44,M44_r7]⟩
 | 9,_ => exact ⟨0,by simp [M44,M44_r7]⟩
 | 10,_ => exact ⟨0,by simp [M44,M44_r7]⟩
 | 11,_ => exact ⟨0,by simp [M44,M44_r7]⟩
 | 12,_ => exact ⟨0,by simp [M44,M44_r7]⟩
 | 13,_ => exact ⟨0,by simp [M44,M44_r7]⟩
 | 14,_ => exact ⟨0,by simp [M44,M44_r7]⟩
 | 15,_ => exact ⟨0,by simp [M44,M44_r7]⟩
 | _+16,h => exact absurd h (by omega)
private theorem M44_udn_8 {a b d1 g1 j k m n t:F[X]}
 (pa:udn256 a) (pb:udn256 b) (pd1:udn256 d1) (pg1:udn256 g1)
 (pj:udn256 j) (pk:udn256 k) (pm:udn256 m) (pn:udn256 n) (pt:udn256 t)
 (c:Fin 16):udn256 (M44 a b d1 g1 j k m n t 8 c):=by
 have pj2:udn256 (j ^ 2):=by rw [pow_two];exact pj.mul pj
 have pm2:udn256 (m ^ 2):=by rw [pow_two];exact pm.mul pm
 have pn2:udn256 (n ^ 2):=by rw [pow_two];exact pn.mul pn
 rcases c with ⟨cv,hcv⟩
 match cv,hcv with
 | 0,_ => exact ⟨0,by simp [M44,M44_r8]⟩
 | 1,_ => exact pd1
 | 2,_ => exact pg1
 | 3,_ => exact ⟨0,by simp [M44,M44_r8]⟩
 | 4,_ => exact ⟨0,by simp [M44,M44_r8]⟩
 | 5,_ => exact ⟨0,by simp [M44,M44_r8]⟩
 | 6,_ => exact ⟨0,by simp [M44,M44_r8]⟩
 | 7,_ => exact ⟨0,by simp [M44,M44_r8]⟩
 | 8,_ => exact udn256_one
 | 9,_ => exact ⟨0,by simp [M44,M44_r8]⟩
 | 10,_ => exact ⟨0,by simp [M44,M44_r8]⟩
 | 11,_ => exact ⟨0,by simp [M44,M44_r8]⟩
 | 12,_ => exact ⟨0,by simp [M44,M44_r8]⟩
 | 13,_ => exact ⟨0,by simp [M44,M44_r8]⟩
 | 14,_ => exact ⟨0,by simp [M44,M44_r8]⟩
 | 15,_ => exact ⟨0,by simp [M44,M44_r8]⟩
 | _+16,h => exact absurd h (by omega)
private theorem M44_udn_9 {a b d1 g1 j k m n t:F[X]}
 (pa:udn256 a) (pb:udn256 b) (pd1:udn256 d1) (pg1:udn256 g1)
 (pj:udn256 j) (pk:udn256 k) (pm:udn256 m) (pn:udn256 n) (pt:udn256 t)
 (c:Fin 16):udn256 (M44 a b d1 g1 j k m n t 9 c):=by
 have pj2:udn256 (j ^ 2):=by rw [pow_two];exact pj.mul pj
 have pm2:udn256 (m ^ 2):=by rw [pow_two];exact pm.mul pm
 have pn2:udn256 (n ^ 2):=by rw [pow_two];exact pn.mul pn
 rcases c with ⟨cv,hcv⟩
 match cv,hcv with
 | 0,_ => exact (pd1.mul pk)
 | 1,_ => exact (pd1.mul pj)
 | 2,_ => exact pd1
 | 3,_ => exact pg1
 | 4,_ => exact ⟨0,by simp [M44,M44_r9]⟩
 | 5,_ => exact ⟨0,by simp [M44,M44_r9]⟩
 | 6,_ => exact ⟨0,by simp [M44,M44_r9]⟩
 | 7,_ => exact ⟨0,by simp [M44,M44_r9]⟩
 | 8,_ => exact ⟨0,by simp [M44,M44_r9]⟩
 | 9,_ => exact udn256_one
 | 10,_ => exact ⟨0,by simp [M44,M44_r9]⟩
 | 11,_ => exact ⟨0,by simp [M44,M44_r9]⟩
 | 12,_ => exact ⟨0,by simp [M44,M44_r9]⟩
 | 13,_ => exact ⟨0,by simp [M44,M44_r9]⟩
 | 14,_ => exact ⟨0,by simp [M44,M44_r9]⟩
 | 15,_ => exact ⟨0,by simp [M44,M44_r9]⟩
 | _+16,h => exact absurd h (by omega)
private theorem M44_udn_10 {a b d1 g1 j k m n t:F[X]}
 (pa:udn256 a) (pb:udn256 b) (pd1:udn256 d1) (pg1:udn256 g1)
 (pj:udn256 j) (pk:udn256 k) (pm:udn256 m) (pn:udn256 n) (pt:udn256 t)
 (c:Fin 16):udn256 (M44 a b d1 g1 j k m n t 10 c):=by
 have pj2:udn256 (j ^ 2):=by rw [pow_two];exact pj.mul pj
 have pm2:udn256 (m ^ 2):=by rw [pow_two];exact pm.mul pm
 have pn2:udn256 (n ^ 2):=by rw [pow_two];exact pn.mul pn
 rcases c with ⟨cv,hcv⟩
 match cv,hcv with
 | 0,_ => exact (pg1.mul pt)
 | 1,_ => exact (pg1.mul pn)
 | 2,_ => exact (pg1.mul pm)
 | 3,_ => exact pd1
 | 4,_ => exact ⟨0,by simp [M44,M44_r10]⟩
 | 5,_ => exact ⟨0,by simp [M44,M44_r10]⟩
 | 6,_ => exact ⟨0,by simp [M44,M44_r10]⟩
 | 7,_ => exact ⟨0,by simp [M44,M44_r10]⟩
 | 8,_ => exact ⟨0,by simp [M44,M44_r10]⟩
 | 9,_ => exact ⟨0,by simp [M44,M44_r10]⟩
 | 10,_ => exact udn256_one
 | 11,_ => exact ⟨0,by simp [M44,M44_r10]⟩
 | 12,_ => exact ⟨0,by simp [M44,M44_r10]⟩
 | 13,_ => exact ⟨0,by simp [M44,M44_r10]⟩
 | 14,_ => exact ⟨0,by simp [M44,M44_r10]⟩
 | 15,_ => exact ⟨0,by simp [M44,M44_r10]⟩
 | _+16,h => exact absurd h (by omega)
private theorem M44_udn_11 {a b d1 g1 j k m n t:F[X]}
 (pa:udn256 a) (pb:udn256 b) (pd1:udn256 d1) (pg1:udn256 g1)
 (pj:udn256 j) (pk:udn256 k) (pm:udn256 m) (pn:udn256 n) (pt:udn256 t)
 (c:Fin 16):udn256 (M44 a b d1 g1 j k m n t 11 c):=by
 have pj2:udn256 (j ^ 2):=by rw [pow_two];exact pj.mul pj
 have pm2:udn256 (m ^ 2):=by rw [pow_two];exact pm.mul pm
 have pn2:udn256 (n ^ 2):=by rw [pow_two];exact pn.mul pn
 rcases c with ⟨cv,hcv⟩
 match cv,hcv with
 | 0,_ => exact ((pd1.mul pt).add ((pg1.mul pk).mul pn))
 | 1,_ => exact (((pd1.mul pn).add ((pg1.mul pj).mul pn)).add (pg1.mul pt))
 | 2,_ => exact (((pd1.mul pk).add (pd1.mul pm)).add (pg1.mul pn))
 | 3,_ => exact ((pd1.mul pj).add (pg1.mul pm))
 | 4,_ => exact ⟨0,by simp [M44,M44_r11]⟩
 | 5,_ => exact ⟨0,by simp [M44,M44_r11]⟩
 | 6,_ => exact ⟨0,by simp [M44,M44_r11]⟩
 | 7,_ => exact ⟨0,by simp [M44,M44_r11]⟩
 | 8,_ => exact ⟨0,by simp [M44,M44_r11]⟩
 | 9,_ => exact ⟨0,by simp [M44,M44_r11]⟩
 | 10,_ => exact ⟨0,by simp [M44,M44_r11]⟩
 | 11,_ => exact udn256_one
 | 12,_ => exact ⟨0,by simp [M44,M44_r11]⟩
 | 13,_ => exact ⟨0,by simp [M44,M44_r11]⟩
 | 14,_ => exact ⟨0,by simp [M44,M44_r11]⟩
 | 15,_ => exact ⟨0,by simp [M44,M44_r11]⟩
 | _+16,h => exact absurd h (by omega)
private theorem M44_udn_12 {a b d1 g1 j k m n t:F[X]}
 (pa:udn256 a) (pb:udn256 b) (pd1:udn256 d1) (pg1:udn256 g1)
 (pj:udn256 j) (pk:udn256 k) (pm:udn256 m) (pn:udn256 n) (pt:udn256 t)
 (c:Fin 16):udn256 (M44 a b d1 g1 j k m n t 12 c):=by
 have pj2:udn256 (j ^ 2):=by rw [pow_two];exact pj.mul pj
 have pm2:udn256 (m ^ 2):=by rw [pow_two];exact pm.mul pm
 have pn2:udn256 (n ^ 2):=by rw [pow_two];exact pn.mul pn
 rcases c with ⟨cv,hcv⟩
 match cv,hcv with
 | 0,_ => exact (((pa.mul pd1).mul pk).add ((pb.mul pg1).mul pt))
 | 1,_ => exact (((pa.mul pd1).mul pj).add ((pb.mul pg1).mul pn))
 | 2,_ => exact ((pa.mul pd1).add ((pb.mul pg1).mul pm))
 | 3,_ => exact ((pa.mul pg1).add (pb.mul pd1))
 | 4,_ => exact ⟨0,by simp [M44,M44_r12]⟩
 | 5,_ => exact pd1
 | 6,_ => exact pg1
 | 7,_ => exact ⟨0,by simp [M44,M44_r12]⟩
 | 8,_ => exact ⟨0,by simp [M44,M44_r12]⟩
 | 9,_ => exact pa
 | 10,_ => exact pb
 | 11,_ => exact ⟨0,by simp [M44,M44_r12]⟩
 | 12,_ => exact udn256_one
 | 13,_ => exact ⟨0,by simp [M44,M44_r12]⟩
 | 14,_ => exact ⟨0,by simp [M44,M44_r12]⟩
 | 15,_ => exact ⟨0,by simp [M44,M44_r12]⟩
 | _+16,h => exact absurd h (by omega)
private theorem M44_udn_13 {a b d1 g1 j k m n t:F[X]}
 (pa:udn256 a) (pb:udn256 b) (pd1:udn256 d1) (pg1:udn256 g1)
 (pj:udn256 j) (pk:udn256 k) (pm:udn256 m) (pn:udn256 n) (pt:udn256 t)
 (c:Fin 16):udn256 (M44 a b d1 g1 j k m n t 13 c):=by
 have pj2:udn256 (j ^ 2):=by rw [pow_two];exact pj.mul pj
 have pm2:udn256 (m ^ 2):=by rw [pow_two];exact pm.mul pm
 have pn2:udn256 (n ^ 2):=by rw [pow_two];exact pn.mul pn
 rcases c with ⟨cv,hcv⟩
 match cv,hcv with
 | 0,_ => exact ((((((pa.mul pd1).mul pj).mul pk).add ((pa.mul pg1).mul pt)).add ((pb.mul pd1).mul pt)).add (((pb.mul pg1).mul pk).mul pn))
 | 1,_ => exact (((((((pa.mul pd1).mul pj2).add ((pa.mul pd1).mul pk)).add ((pa.mul pg1).mul pn)).add ((pb.mul pd1).mul pn)).add (((pb.mul pg1).mul pj).mul pn)).add ((pb.mul pg1).mul pt))
 | 2,_ => exact (((((((pa.mul pd1).mul pj).add ((pa.mul pg1).mul pk)).add ((pa.mul pg1).mul pm)).add ((pb.mul pd1).mul pk)).add ((pb.mul pd1).mul pm)).add ((pb.mul pg1).mul pn))
 | 3,_ => exact ((((pa.mul pd1).add ((pa.mul pg1).mul pj)).add ((pb.mul pd1).mul pj)).add ((pb.mul pg1).mul pm))
 | 4,_ => exact (pd1.mul pk)
 | 5,_ => exact (pd1.mul pj)
 | 6,_ => exact pd1
 | 7,_ => exact pg1
 | 8,_ => exact (pa.mul pk)
 | 9,_ => exact (pa.mul pj)
 | 10,_ => exact pa
 | 11,_ => exact pb
 | 12,_ => exact ⟨0,by simp [M44,M44_r13]⟩
 | 13,_ => exact udn256_one
 | 14,_ => exact ⟨0,by simp [M44,M44_r13]⟩
 | 15,_ => exact ⟨0,by simp [M44,M44_r13]⟩
 | _+16,h => exact absurd h (by omega)
private theorem M44_udn_14 {a b d1 g1 j k m n t:F[X]}
 (pa:udn256 a) (pb:udn256 b) (pd1:udn256 d1) (pg1:udn256 g1)
 (pj:udn256 j) (pk:udn256 k) (pm:udn256 m) (pn:udn256 n) (pt:udn256 t)
 (c:Fin 16):udn256 (M44 a b d1 g1 j k m n t 14 c):=by
 have pj2:udn256 (j ^ 2):=by rw [pow_two];exact pj.mul pj
 have pm2:udn256 (m ^ 2):=by rw [pow_two];exact pm.mul pm
 have pn2:udn256 (n ^ 2):=by rw [pow_two];exact pn.mul pn
 rcases c with ⟨cv,hcv⟩
 match cv,hcv with
 | 0,_ => exact (((((pa.mul pd1).mul pt).add (((pa.mul pg1).mul pk).mul pn)).add (((pb.mul pd1).mul pk).mul pn)).add (((pb.mul pg1).mul pm).mul pt))
 | 1,_ => exact (((((((pa.mul pd1).mul pn).add (((pa.mul pg1).mul pj).mul pn)).add ((pa.mul pg1).mul pt)).add (((pb.mul pd1).mul pj).mul pn)).add ((pb.mul pd1).mul pt)).add (((pb.mul pg1).mul pm).mul pn))
 | 2,_ => exact (((((((pa.mul pd1).mul pk).add ((pa.mul pd1).mul pm)).add ((pa.mul pg1).mul pn)).add ((pb.mul pd1).mul pn)).add ((pb.mul pg1).mul pm2)).add ((pb.mul pg1).mul pt))
 | 3,_ => exact (((((pa.mul pd1).mul pj).add ((pa.mul pg1).mul pm)).add ((pb.mul pd1).mul pm)).add ((pb.mul pg1).mul pn))
 | 4,_ => exact (pg1.mul pt)
 | 5,_ => exact (pg1.mul pn)
 | 6,_ => exact (pg1.mul pm)
 | 7,_ => exact pd1
 | 8,_ => exact (pb.mul pt)
 | 9,_ => exact (pb.mul pn)
 | 10,_ => exact (pb.mul pm)
 | 11,_ => exact pa
 | 12,_ => exact ⟨0,by simp [M44,M44_r14]⟩
 | 13,_ => exact ⟨0,by simp [M44,M44_r14]⟩
 | 14,_ => exact udn256_one
 | 15,_ => exact ⟨0,by simp [M44,M44_r14]⟩
 | _+16,h => exact absurd h (by omega)
private theorem M44_udn_15 {a b d1 g1 j k m n t:F[X]}
 (pa:udn256 a) (pb:udn256 b) (pd1:udn256 d1) (pg1:udn256 g1)
 (pj:udn256 j) (pk:udn256 k) (pm:udn256 m) (pn:udn256 n) (pt:udn256 t)
 (c:Fin 16):udn256 (M44 a b d1 g1 j k m n t 15 c):=by
 have pj2:udn256 (j ^ 2):=by rw [pow_two];exact pj.mul pj
 have pm2:udn256 (m ^ 2):=by rw [pow_two];exact pm.mul pm
 have pn2:udn256 (n ^ 2):=by rw [pow_two];exact pn.mul pn
 rcases c with ⟨cv,hcv⟩
 match cv,hcv with
 | 0,_ => exact ((((((((((((pa.mul pd1).mul pj).mul pt).add (((pa.mul pd1).mul pk).mul pn)).add ((((pa.mul pg1).mul pj).mul pk).mul pn)).add (((pa.mul pg1).mul pk).mul pt)).add (((pa.mul pg1).mul pm).mul pt)).add ((((pb.mul pd1).mul pj).mul pk).mul pn)).add (((pb.mul pd1).mul pk).mul pt)).add (((pb.mul pd1).mul pm).mul pt)).add ((((pb.mul pg1).mul pk).mul pm).mul pn)).add (((pb.mul pg1).mul pn).mul pt))
 | 1,_ => exact (((((((((((((pa.mul pd1).mul pt).add (((pa.mul pg1).mul pj).mul pt)).add (((pa.mul pg1).mul pj2).mul pn)).add (((pa.mul pg1).mul pk).mul pn)).add (((pa.mul pg1).mul pm).mul pn)).add (((pb.mul pd1).mul pj).mul pt)).add (((pb.mul pd1).mul pj2).mul pn)).add (((pb.mul pd1).mul pk).mul pn)).add (((pb.mul pd1).mul pm).mul pn)).add ((((pb.mul pg1).mul pj).mul pm).mul pn)).add (((pb.mul pg1).mul pm).mul pt)).add ((pb.mul pg1).mul pn2))
 | 2,_ => exact ((((((((((((((pa.mul pd1).mul pj).mul pk).add (((pa.mul pd1).mul pj).mul pm)).add ((pa.mul pd1).mul pn)).add (((pa.mul pg1).mul pj).mul pn)).add (((pa.mul pg1).mul pk).mul pm)).add ((pa.mul pg1).mul pm2)).add ((pa.mul pg1).mul pt)).add (((pb.mul pd1).mul pj).mul pn)).add (((pb.mul pd1).mul pk).mul pm)).add ((pb.mul pd1).mul pm2)).add ((pb.mul pd1).mul pt)).add (((pb.mul pg1).mul pk).mul pn))
 | 3,_ => exact (((((((((((pa.mul pd1).mul pj2).add ((pa.mul pd1).mul pk)).add ((pa.mul pd1).mul pm)).add (((pa.mul pg1).mul pj).mul pm)).add ((pa.mul pg1).mul pn)).add (((pb.mul pd1).mul pj).mul pm)).add ((pb.mul pd1).mul pn)).add (((pb.mul pg1).mul pj).mul pn)).add ((pb.mul pg1).mul pm2)).add ((pb.mul pg1).mul pt))
 | 4,_ => exact ((pd1.mul pt).add ((pg1.mul pk).mul pn))
 | 5,_ => exact (((pd1.mul pn).add ((pg1.mul pj).mul pn)).add (pg1.mul pt))
 | 6,_ => exact (((pd1.mul pk).add (pd1.mul pm)).add (pg1.mul pn))
 | 7,_ => exact ((pd1.mul pj).add (pg1.mul pm))
 | 8,_ => exact ((pa.mul pt).add ((pb.mul pk).mul pn))
 | 9,_ => exact (((pa.mul pn).add ((pb.mul pj).mul pn)).add (pb.mul pt))
 | 10,_ => exact (((pa.mul pk).add (pa.mul pm)).add (pb.mul pn))
 | 11,_ => exact ((pa.mul pj).add (pb.mul pm))
 | 12,_ => exact ⟨0,by simp [M44,M44_r15]⟩
 | 13,_ => exact ⟨0,by simp [M44,M44_r15]⟩
 | 14,_ => exact ⟨0,by simp [M44,M44_r15]⟩
 | 15,_ => exact udn256_one
 | _+16,h => exact absurd h (by omega)
private theorem M44_udn {a b d1 g1 j k m n t:F[X]}
 (pa:udn256 a) (pb:udn256 b) (pd1:udn256 d1) (pg1:udn256 g1)
 (pj:udn256 j) (pk:udn256 k) (pm:udn256 m) (pn:udn256 n) (pt:udn256 t)
 (r c:Fin 16):udn256 (M44 a b d1 g1 j k m n t r c):=by
 rcases r with ⟨rv,hrv⟩
 match rv,hrv with
 | 0,_ => exact M44_udn_0 pa pb pd1 pg1 pj pk pm pn pt c
 | 1,_ => exact M44_udn_1 pa pb pd1 pg1 pj pk pm pn pt c
 | 2,_ => exact M44_udn_2 pa pb pd1 pg1 pj pk pm pn pt c
 | 3,_ => exact M44_udn_3 pa pb pd1 pg1 pj pk pm pn pt c
 | 4,_ => exact M44_udn_4 pa pb pd1 pg1 pj pk pm pn pt c
 | 5,_ => exact M44_udn_5 pa pb pd1 pg1 pj pk pm pn pt c
 | 6,_ => exact M44_udn_6 pa pb pd1 pg1 pj pk pm pn pt c
 | 7,_ => exact M44_udn_7 pa pb pd1 pg1 pj pk pm pn pt c
 | 8,_ => exact M44_udn_8 pa pb pd1 pg1 pj pk pm pn pt c
 | 9,_ => exact M44_udn_9 pa pb pd1 pg1 pj pk pm pn pt c
 | 10,_ => exact M44_udn_10 pa pb pd1 pg1 pj pk pm pn pt c
 | 11,_ => exact M44_udn_11 pa pb pd1 pg1 pj pk pm pn pt c
 | 12,_ => exact M44_udn_12 pa pb pd1 pg1 pj pk pm pn pt c
 | 13,_ => exact M44_udn_13 pa pb pd1 pg1 pj pk pm pn pt c
 | 14,_ => exact M44_udn_14 pa pb pd1 pg1 pj pk pm pn pt c
 | 15,_ => exact M44_udn_15 pa pb pd1 pg1 pj pk pm pn pt c
 | _+16,h => exact absurd h (by omega)
private theorem g44_row_0 {E L T N V W a b d1 g1 j k m n t:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L+t) :
 A44 E L T V W a b d1 g1 ⟨0,by decide⟩=∑ col:Fin 16,M44 a b d1 g1 j k m n t ⟨0,by decide⟩ col*B44 E L T N V W a b d1 g1 j m n col:=by
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,A44,M44,M44_r0,B44,
  zero_mul,one_mul,mul_zero,mul_one,add_zero,zero_add]
private theorem g44_row_1 {E L T N V W a b d1 g1 j k m n t:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L+t) :
 A44 E L T V W a b d1 g1 ⟨1,by decide⟩=∑ col:Fin 16,M44 a b d1 g1 j k m n t ⟨1,by decide⟩ col*B44 E L T N V W a b d1 g1 j m n col:=by
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,A44,M44,M44_r1,B44,
  zero_mul,one_mul,mul_zero,mul_one,add_zero,zero_add]
 ring
private theorem g44_row_2 {E L T N V W a b d1 g1 j k m n t:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L+t) :
 A44 E L T V W a b d1 g1 ⟨2,by decide⟩=∑ col:Fin 16,M44 a b d1 g1 j k m n t ⟨2,by decide⟩ col*B44 E L T N V W a b d1 g1 j m n col:=by
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,A44,M44,M44_r2,B44,
  zero_mul,one_mul,mul_zero,mul_one,add_zero,zero_add]
 ring
private theorem g44_row_3 {E L T N V W a b d1 g1 j k m n t:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L+t) :
 A44 E L T V W a b d1 g1 ⟨3,by decide⟩=∑ col:Fin 16,M44 a b d1 g1 j k m n t ⟨3,by decide⟩ col*B44 E L T N V W a b d1 g1 j m n col:=by
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,A44,M44,M44_r3,B44,
  zero_mul,one_mul,mul_zero,mul_one,add_zero,zero_add]
 ring
private theorem g44_row_4 {E L T N V W a b d1 g1 j k m n t:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L+t) :
 A44 E L T V W a b d1 g1 ⟨4,by decide⟩=∑ col:Fin 16,M44 a b d1 g1 j k m n t ⟨4,by decide⟩ col*B44 E L T N V W a b d1 g1 j m n col:=by
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,A44,M44,M44_r4,B44,
  zero_mul,one_mul,mul_zero,mul_one,add_zero,zero_add]
 ring
private theorem g44_row_5 {E L T N V W a b d1 g1 j k m n t:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L+t) :
 A44 E L T V W a b d1 g1 ⟨5,by decide⟩=∑ col:Fin 16,M44 a b d1 g1 j k m n t ⟨5,by decide⟩ col*B44 E L T N V W a b d1 g1 j m n col:=by
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,A44,M44,M44_r5,B44,
  zero_mul,one_mul,mul_zero,mul_one,add_zero,zero_add]
 linear_combination (E ^ 3*a)*ll
private theorem g44_row_6 {E L T N V W a b d1 g1 j k m n t:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L+t) :
 A44 E L T V W a b d1 g1 ⟨6,by decide⟩=∑ col:Fin 16,M44 a b d1 g1 j k m n t ⟨6,by decide⟩ col*B44 E L T N V W a b d1 g1 j m n col:=by
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,A44,M44,M44_r6,B44,
  zero_mul,one_mul,mul_zero,mul_one,add_zero,zero_add]
 linear_combination (E ^ 3*b)*tt
private theorem g44_row_7 {E L T N V W a b d1 g1 j k m n t:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L+t) :
 A44 E L T V W a b d1 g1 ⟨7,by decide⟩=∑ col:Fin 16,M44 a b d1 g1 j k m n t ⟨7,by decide⟩ col*B44 E L T N V W a b d1 g1 j m n col:=by
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,A44,M44,M44_r7,B44,
  zero_mul,one_mul,mul_zero,mul_one,add_zero,zero_add]
 linear_combination (E ^ 3*T*a+E ^ 3*b*n)*ll+(E ^ 3*L*b+E ^ 3*a)*tt
private theorem g44_row_8 {E L T N V W a b d1 g1 j k m n t:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L+t) :
 A44 E L T V W a b d1 g1 ⟨8,by decide⟩=∑ col:Fin 16,M44 a b d1 g1 j k m n t ⟨8,by decide⟩ col*B44 E L T N V W a b d1 g1 j m n col:=by
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,A44,M44,M44_r8,B44,
  zero_mul,one_mul,mul_zero,mul_one,add_zero,zero_add]
 ring
private theorem g44_row_9 {E L T N V W a b d1 g1 j k m n t:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L+t) :
 A44 E L T V W a b d1 g1 ⟨9,by decide⟩=∑ col:Fin 16,M44 a b d1 g1 j k m n t ⟨9,by decide⟩ col*B44 E L T N V W a b d1 g1 j m n col:=by
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,A44,M44,M44_r9,B44,
  zero_mul,one_mul,mul_zero,mul_one,add_zero,zero_add]
 linear_combination (E ^ 3*d1)*ll
private theorem g44_row_10 {E L T N V W a b d1 g1 j k m n t:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L+t) :
 A44 E L T V W a b d1 g1 ⟨10,by decide⟩=∑ col:Fin 16,M44 a b d1 g1 j k m n t ⟨10,by decide⟩ col*B44 E L T N V W a b d1 g1 j m n col:=by
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,A44,M44,M44_r10,B44,
  zero_mul,one_mul,mul_zero,mul_one,add_zero,zero_add]
 linear_combination (E ^ 3*g1)*tt
private theorem g44_row_11 {E L T N V W a b d1 g1 j k m n t:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L+t) :
 A44 E L T V W a b d1 g1 ⟨11,by decide⟩=∑ col:Fin 16,M44 a b d1 g1 j k m n t ⟨11,by decide⟩ col*B44 E L T N V W a b d1 g1 j m n col:=by
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,A44,M44,M44_r11,B44,
  zero_mul,one_mul,mul_zero,mul_one,add_zero,zero_add]
 linear_combination (E ^ 3*T*d1+E ^ 3*g1*n)*ll+(E ^ 3*L*g1+E ^ 3*d1)*tt
private theorem g44_row_12 {E L T N V W a b d1 g1 j k m n t:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L+t) :
 A44 E L T V W a b d1 g1 ⟨12,by decide⟩=∑ col:Fin 16,M44 a b d1 g1 j k m n t ⟨12,by decide⟩ col*B44 E L T N V W a b d1 g1 j m n col:=by
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,A44,M44,M44_r12,B44,
  zero_mul,one_mul,mul_zero,mul_one,add_zero,zero_add]
 have h2:(2:F[X])=0:=CharTwo.two_eq_zero
 set C0:=a*d1*k+b*g1*t;set C1:=a*d1*j+b*g1*n;set C2:=a*d1+b*g1*m;set C3:=a*g1+b*d1
 have hE0:(a*L+b*T)*(d1*L+g1*T)=
  N*b*g1+C0+C1*L+C2*T+C3*(L*T) +
  (g1)*(N*b)+(b)*(N*g1):=by
  dsimp only [C0,C1,C2,C3]
  have h0:(a*L+b*T)*(d1*L+g1*T)=a*d1*L ^ 2+(a*g1+b*d1)*(L*T)+b*g1*T ^ 2:=by ring
  rw [h0,ll,tt];linear_combination (-N*b*g1)*h2
 have hsplit:(V+(a*L+b*T)*E)*(W+(d1*L+g1*T)*E ^ 2)=
  V*W+(a*L+b*T)*E*W+V*(d1*L+g1*T)*E ^ 2+(a*L+b*T)*(d1*L+g1*T)*E ^ 3:=by ring
 rw [hsplit,hE0];clear_value C0 C1 C2 C3;ring
private theorem g44_row_13 {E L T N V W a b d1 g1 j k m n t:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L+t) :
 A44 E L T V W a b d1 g1 ⟨13,by decide⟩=∑ col:Fin 16,M44 a b d1 g1 j k m n t ⟨13,by decide⟩ col*B44 E L T N V W a b d1 g1 j m n col:=by
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,A44,M44,M44_r13,B44,
  zero_mul,one_mul,mul_zero,mul_one,add_zero,zero_add]
 have h2:(2:F[X])=0:=CharTwo.two_eq_zero
 have hL3:=g44_hL3 ll tt;have hL2T:=g44_hL2T ll tt;have hLT2:=g44_hLT2 ll tt
 set C0:=a*d1*j*k+a*g1*t+b*d1*t+b*g1*k*n;set C1:=a*d1*j ^ 2+a*d1*k+a*g1*n+b*d1*n+b*g1*j*n+b*g1*t;set C2:=a*d1*j+a*g1*k+a*g1*m+b*d1*k+b*d1*m+b*g1*n;set C3:=a*d1+a*g1*j+b*d1*j+b*g1*m
 have hE0:L*(a*L+b*T)*(d1*L+g1*T)=
  (L*N*b*g1+N*a*g1+N*b*d1)+C0+C1*L+C2*T+C3*(L*T) +
  ((d1)*(N*b)+(g1)*(L*N*b+N*a))+((a)*(N*g1)+(b)*(L*N*g1+N*d1)):=by
  dsimp only [C0,C1,C2,C3]
  have h0:L*(a*L+b*T)*(d1*L+g1*T)=a*d1*L ^ 3+(a*g1+b*d1)*(L ^ 2*T)+b*g1*(L*T ^ 2):=by ring
  rw [h0,hL3,hL2T,hLT2];linear_combination (-L*N*b*g1-N*a*g1-N*b*d1)*h2
 have hW:L*(a*L+b*T)*E*W=
  a*k*E*W+a*j*E*L*W+a*E*T*W+b*E*L*T*W:=by linear_combination (E*W*a)*ll
 have hV:L*V*(d1*L+g1*T)*E ^ 2=
  d1*k*E ^ 2*V+d1*j*E ^ 2*L*V+d1*E ^ 2*T*V+g1*E ^ 2*L*T*V:=by linear_combination (E ^ 2*V*d1)*ll
 have hsplit:L*((V+(a*L+b*T)*E)*(W+(d1*L+g1*T)*E ^ 2))=
  L*V*W+L*(a*L+b*T)*E*W+L*V*(d1*L+g1*T)*E ^ 2+L*(a*L+b*T)*(d1*L+g1*T)*E ^ 3:=by ring
 rw [hsplit,hW,hV,hE0];clear_value C0 C1 C2 C3;ring
private theorem g44_row_14 {E L T N V W a b d1 g1 j k m n t:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L+t) :
 A44 E L T V W a b d1 g1 ⟨14,by decide⟩=∑ col:Fin 16,M44 a b d1 g1 j k m n t ⟨14,by decide⟩ col*B44 E L T N V W a b d1 g1 j m n col:=by
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,A44,M44,M44_r14,B44,
  zero_mul,one_mul,mul_zero,mul_one,add_zero,zero_add]
 have h2:(2:F[X])=0:=CharTwo.two_eq_zero
 have hL2T:=g44_hL2T ll tt;have hLT2:=g44_hLT2 ll tt;have hT3:=g44_hT3 ll tt
 set C0:=a*d1*t+a*g1*k*n+b*d1*k*n+b*g1*m*t;set C1:=a*d1*n+a*g1*j*n+a*g1*t+b*d1*j*n+b*d1*t+b*g1*m*n;set C2:=a*d1*k+a*d1*m+a*g1*n+b*d1*n+b*g1*m ^ 2+b*g1*t;set C3:=a*d1*j+a*g1*m+b*d1*m+b*g1*n
 have hE0:T*(a*L+b*T)*(d1*L+g1*T)=
  (N*T*b*g1+N*a*d1+N*b*g1*m)+C0+C1*L+C2*T+C3*(L*T) +
  ((g1*m)*(N*b)+(d1)*(L*N*b+N*a))+((b*m)*(N*g1)+(a)*(L*N*g1+N*d1)):=by
  dsimp only [C0,C1,C2,C3]
  have h0:T*(a*L+b*T)*(d1*L+g1*T)=a*d1*(L ^ 2*T)+(a*g1+b*d1)*(L*T ^ 2)+b*g1*T ^ 3:=by ring
  rw [h0,hL2T,hLT2,hT3];linear_combination (-N*a*d1-N*b*g1*m)*h2
 have hW:T*(a*L+b*T)*E*W=E*N*W*b +
  b*t*E*W+b*n*E*L*W+b*m*E*T*W+a*E*L*T*W:=by linear_combination (E*W*b)*tt
 have hV:T*V*(d1*L+g1*T)*E ^ 2=E ^ 2*N*V*g1 +
  g1*t*E ^ 2*V+g1*n*E ^ 2*L*V+g1*m*E ^ 2*T*V+d1*E ^ 2*L*T*V:=by linear_combination (E ^ 2*V*g1)*tt
 have hsplit:T*((V+(a*L+b*T)*E)*(W+(d1*L+g1*T)*E ^ 2))=
  T*V*W+T*(a*L+b*T)*E*W+T*V*(d1*L+g1*T)*E ^ 2+T*(a*L+b*T)*(d1*L+g1*T)*E ^ 3:=by ring
 rw [hsplit,hW,hV,hE0];clear_value C0 C1 C2 C3;ring
private theorem g44_row_15 {E L T N V W a b d1 g1 j k m n t:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L+t) :
 A44 E L T V W a b d1 g1 ⟨15,by decide⟩=∑ col:Fin 16,M44 a b d1 g1 j k m n t ⟨15,by decide⟩ col*B44 E L T N V W a b d1 g1 j m n col:=by
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,A44,M44,M44_r15,B44,
  zero_mul,one_mul,mul_zero,mul_one,add_zero,zero_add]
 have h2:(2:F[X])=0:=CharTwo.two_eq_zero
 have hL2T:=g44_hL2T ll tt;have hLT2:=g44_hLT2 ll tt
 have hL3T:=g44_hL3T ll tt;have hL2T2:=g44_hL2T2 ll tt;have hLT3:=g44_hLT3 ll tt
 set C0:=a*d1*j*t+a*d1*k*n+a*g1*j*k*n+a*g1*k*t+a*g1*m*t+b*d1*j*k*n+b*d1*k*t+b*d1*m*t+b*g1*k*m*n+b*g1*n*t;set C1:=a*d1*t+a*g1*j*t+a*g1*j ^ 2*n+a*g1*k*n+a*g1*m*n+b*d1*j*t+b*d1*j ^ 2*n+b*d1*k*n+b*d1*m*n+b*g1*j*m*n+b*g1*m*t+b*g1*n ^ 2;set C2:=a*d1*j*k+a*d1*j*m+a*d1*n+a*g1*j*n+a*g1*k*m+a*g1*m ^ 2+a*g1*t+b*d1*j*n+b*d1*k*m+b*d1*m ^ 2+b*d1*t+b*g1*k*n;set C3:=a*d1*j ^ 2+a*d1*k+a*d1*m+a*g1*j*m+a*g1*n+b*d1*j*m+b*d1*n+b*g1*j*n+b*g1*m ^ 2+b*g1*t
 set C4:=d1*t+g1*k*n;set C5:=d1*n+g1*j*n+g1*t;set C6:=d1*k+d1*m+g1*n;set C7:=d1*j+g1*m
 set C8:=a*t+b*k*n;set C9:=a*n+b*j*n+b*t;set C10:=a*k+a*m+b*n;set C11:=a*j+b*m
 have hW:L*T*((a*L+b*T)*E)*W=
  (E*L*N*W*b+E*N*W*a)+C8*(E*W)+C9*(E*L*W)+C10*(E*T*W)+C11*(E*L*T*W):=by
  dsimp only [C8,C9,C10,C11]
  have h0:L*T*((a*L+b*T)*E)*W=(a*(L ^ 2*T)+b*(L*T ^ 2))*(E*W):=by ring
  rw [h0,hL2T,hLT2];ring
 have hV:L*T*V*((d1*L+g1*T)*E ^ 2)=
  (E ^ 2*L*N*V*g1+E ^ 2*N*V*d1)+C4*(E ^ 2*V)+C5*(E ^ 2*L*V)+C6*(E ^ 2*T*V)+C7*(E ^ 2*L*T*V):=by
  dsimp only [C4,C5,C6,C7]
  have h0:L*T*V*((d1*L+g1*T)*E ^ 2)=(d1*(L ^ 2*T)+g1*(L*T ^ 2))*(E ^ 2*V):=by ring
  rw [h0,hL2T,hLT2];ring
 have hE0:L*T*(a*L+b*T)*(d1*L+g1*T)=
  (L*N*T*b*g1+L*N*a*d1+L*N*b*g1*m +
   N*T*a*g1+N*T*b*d1+N*a*d1*j +
   N*a*g1*m+N*b*d1*m+N*b*g1*n) +
  C0+C1*L+C2*T+C3*(L*T) +
  (C6*(N*b)+C7*(L*N*b+N*a)) +
  (C10*(N*g1)+C11*(L*N*g1+N*d1)):=by
  have had:L ^ 3*T=L*N+L*T*j ^ 2+L*T*k+L*T*m+L*t+3*N*j+T*j*k+T*j*m+T*n+j*t+k*n:=by rw [hL3T];linear_combination (-N*j)*h2
  have hag:L ^ 2*T ^ 2=L*N*j+L*T*j*m+L*T*n+L*j ^ 2*n+L*j*t+L*k*n+L*m*n+N*T+N*k+3*N*m+T*j*n+T*k*m+T*m ^ 2+T*t+j*k*n+k*t+m*t:=by rw [hL2T2];linear_combination (-N*m)*h2
  have hbg:L*T ^ 3=L*N*T+3*L*N*m+L*T*j*n+L*T*m ^ 2+L*T*t+L*j*m*n+L*m*t+L*n ^ 2+3*N*n+T*k*n+k*m*n+n*t:=by rw [hLT3];linear_combination (-L*N*m-N*n)*h2
  have h0:L*T*(a*L+b*T)*(d1*L+g1*T)=a*d1*(L ^ 3*T)+(a*g1+b*d1)*(L ^ 2*T ^ 2)+b*g1*(L*T ^ 3):=by ring
  rw [h0,had,hag,hbg]
  have h1:C0=a*d1*(j*t+k*n)+(a*g1+b*d1)*(j*k*n+k*t+m*t)+b*g1*(k*m*n+n*t):=by dsimp only [C0];ring
  have h2' : C1=a*d1*t+(a*g1+b*d1)*(j*t+j ^ 2*n+k*n+m*n)+b*g1*(j*m*n+m*t+n ^ 2):=by dsimp only [C1];ring
  have h3:C2=a*d1*(j*k+j*m+n)+(a*g1+b*d1)*(j*n+k*m+m ^ 2+t)+b*g1*(k*n):=by dsimp only [C2];ring
  have h4:C3=a*d1*(j ^ 2+k+m)+(a*g1+b*d1)*(j*m+n)+b*g1*(j*n+m ^ 2+t):=by dsimp only [C3];ring
  have h5a:C6*(N*b)+C7*(L*N*b+N*a)=
   a*d1*(N*j)+a*g1*(N*m)+b*d1*(L*N*j+N*k+N*m)+b*g1*(L*N*m+N*n):=by
   dsimp only [C6,C7];ring
  have h5b:C10*(N*g1)+C11*(L*N*g1+N*d1)=
   a*d1*(N*j)+a*g1*(L*N*j+N*k+N*m)+b*d1*(N*m)+b*g1*(L*N*m+N*n):=by
   dsimp only [C10,C11];ring
  rw [h1,h2',h3,h4,h5a,h5b]
  set S_ad:=a*d1;set S_agbd:=a*g1+b*d1;set S_bg:=b*g1
  have h5ab :
   (a*d1*(N*j)+a*g1*(N*m)+b*d1*(L*N*j+N*k+N*m)+b*g1*(L*N*m+N*n)) +
   (a*d1*(N*j)+a*g1*(L*N*j+N*k+N*m)+b*d1*(N*m)+b*g1*(L*N*m+N*n))=
   S_ad*(2*N*j)+S_agbd*(L*N*j+N*k+2*N*m)+S_bg*(2*L*N*m+2*N*n):=by
   dsimp only [S_ad,S_agbd,S_bg];ring
  have hN:L*N*T*b*g1+L*N*a*d1+L*N*b*g1*m +
   N*T*a*g1+N*T*b*d1+N*a*d1*j +
   N*a*g1*m+N*b*d1*m+N*b*g1*n=
   S_ad*(L*N+N*j)+S_agbd*(N*T+N*m)+S_bg*(L*N*T+L*N*m+N*n):=by
   dsimp only [S_ad,S_agbd,S_bg];ring
  rw [hN,add_assoc _ (_+_+_+_),h5ab];clear_value S_ad S_agbd S_bg
  have t1:(L*N+L*T*j ^ 2+L*T*k+L*T*m+L*t+3*N*j+T*j*k+T*j*m+T*n+j*t+k*n)=(L*N+N*j)+(j*t+k*n)+t*L+(j*k+j*m+n)*T+(j ^ 2+k+m)*(L*T)+2*N*j:=by ring
  have t2:(L*N*j+L*T*j*m+L*T*n+L*j ^ 2*n+L*j*t+L*k*n+L*m*n+N*T+N*k+3*N*m+T*j*n+T*k*m+T*m ^ 2+T*t+j*k*n+k*t+m*t)=(N*T+N*m)+(j*k*n+k*t+m*t)+(j*t+j ^ 2*n+k*n+m*n)*L+(j*n+k*m+m ^ 2+t)*T+(j*m+n)*(L*T)+(L*N*j+N*k+2*N*m):=by ring
  have t3:(L*N*T+3*L*N*m+L*T*j*n+L*T*m ^ 2+L*T*t+L*j*m*n+L*m*t+L*n ^ 2+3*N*n+T*k*n+k*m*n+n*t)=(L*N*T+L*N*m+N*n)+(k*m*n+n*t)+(j*m*n+m*t+n ^ 2)*L+(k*n)*T+(j*n+m ^ 2+t)*(L*T)+(2*L*N*m+2*N*n):=by ring
  linear_combination S_ad*t1+S_agbd*t2+S_bg*t3
 have hsplit:L*T*((V+(a*L+b*T)*E)*(W+(d1*L+g1*T)*E ^ 2))=
  L*T*V*W+L*T*((a*L+b*T)*E)*W+L*T*V*((d1*L+g1*T)*E ^ 2) +
  L*T*(a*L+b*T)*(d1*L+g1*T)*E ^ 3:=by ring
 rw [hsplit,hW,hV,hE0];clear_value C0 C1 C2 C3 C4 C5 C6 C7 C8 C9 C10 C11;ring
private theorem g44_row {E L T N V W a b d1 g1 j k m n t:F[X]}
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L+t) (r:Fin 16) :
 A44 E L T V W a b d1 g1 r=∑ col:Fin 16,M44 a b d1 g1 j k m n t r col*B44 E L T N V W a b d1 g1 j m n col:=by
 rcases r with ⟨rv,hrv⟩
 match rv,hrv with
 | 0,_ => exact g44_row_0 ll tt
 | 1,_ => exact g44_row_1 ll tt
 | 2,_ => exact g44_row_2 ll tt
 | 3,_ => exact g44_row_3 ll tt
 | 4,_ => exact g44_row_4 ll tt
 | 5,_ => exact g44_row_5 ll tt
 | 6,_ => exact g44_row_6 ll tt
 | 7,_ => exact g44_row_7 ll tt
 | 8,_ => exact g44_row_8 ll tt
 | 9,_ => exact g44_row_9 ll tt
 | 10,_ => exact g44_row_10 ll tt
 | 11,_ => exact g44_row_11 ll tt
 | 12,_ => exact g44_row_12 ll tt
 | 13,_ => exact g44_row_13 ll tt
 | 14,_ => exact g44_row_14 ll tt
 | 15,_ => exact g44_row_15 ll tt
 | _+16,h => exact absurd h (by omega)
private theorem udn256_sum {ι : Type} (s:Finset ι) (f : ι->F[X]) (hf : ∀ i ∈ s,udn256 (f i)) :
 udn256 (∑ i ∈ s,f i):=by
 induction s using Finset.cons_induction with
 | empty => exact ⟨0,by simp⟩
 | cons a s ha ih =>
  rw [Finset.sum_cons]
  exact (hf a (Finset.mem_cons_self a s)).add (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi)))
private theorem grid44_core {E L T N V W a b d1 g1 j k m n t:F[X]}
 (en:E ≠ 0) (dl:L.natDegree=128) (dt:T.natDegree=64) (dn:N.natDegree<=32)
 (dv:V.natDegree=E.natDegree+32) (dw:W.natDegree=2*E.natDegree+16)
 (da:a.natDegree=0) (db:b.natDegree=0) (dd1:d1.natDegree=0) (dg1:g1.natDegree=0)
 (dj:j.natDegree=0) (dm:m.natDegree=0) (dn0:n.natDegree=0)
 (pa:udn256 a) (pb:udn256 b) (pd1:udn256 d1) (pg1:udn256 g1)
 (pj:udn256 j) (pk:udn256 k) (pm:udn256 m) (pn:udn256 n) (pt:udn256 t)
 (ll:L ^ 2=T+j*L+k) (tt:T ^ 2=N+m*T+n*L+t)
 (xs:Fin 16->F[X]) (pxs : ∀ i,udn256 (xs i))
 (hrel:(∑ r:Fin 16,xs r*A44 E L T V W a b d1 g1 r)=0) :
 ∀ r:Fin 16,xs r=0:=by
 let B:=B44 E L T N V W a b d1 g1 j m n
 let M:=M44 a b d1 g1 j k m n t
 let yvec:Fin 16->F[X]:=fun col => ∑ r:Fin 16,M r col*xs r
 have hrel2:(∑ col:Fin 16,yvec col*B col)=0:=by
  have h1:(∑ r:Fin 16,xs r * ∑ col:Fin 16,M r col*B col)=0:=by
   simpa only [g44_row ll tt] using hrel
  rw [<- h1]
  simp_rw [yvec,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro col _
  apply Finset.sum_congr rfl;intro r _
  ring
 have pY : ∀ col:Fin 16,udn256 (yvec col):=fun col =>
  udn256_sum Finset.univ _ (fun r _ => (M44_udn pa pb pd1 pg1 pj pk pm pn pt r col).mul (pxs r))
 have ln:L ≠ 0:=by intro z;rw [z,natDegree_zero] at dl;omega
 have tn:T ≠ 0:=by intro z;rw [z,natDegree_zero] at dt;omega
 have vn:V ≠ 0:=by intro z;rw [z,natDegree_zero] at dv;omega
 have wn:W ≠ 0:=by intro z;rw [z,natDegree_zero] at dw;omega
 have ml {p q:F[X]} {x y:ℕ} (hp:p.natDegree<=x) (hq:q.natDegree<=y) :
  (p*q).natDegree<=x+y:=natDegree_mul_le.trans (Nat.add_le_add hp hq)
 have al {p q:F[X]} {x:ℕ} (hp:p.natDegree<=x) (hq:q.natDegree<=x) :
  (p+q).natDegree<=x:=(natDegree_add_le _ _).trans (max_le hp hq)
 have meq {p q:F[X]} {x y:ℕ} (hp:p ≠ 0) (hq:q ≠ 0) (dp:p.natDegree=x) (dq:q.natDegree=y) :
  (p*q).natDegree=x+y:=by rw [natDegree_mul hp hq,dp,dq]
 let f16:Fin 16->ℕ:=fun idx => match idx.val with | 0 => 0 | 1 => 128 | 2 => 64 | 3 => 192 | 4 => 32 | 5 => 160 | 6 => 96 | 7 => 224 | 8 => 16 | 9 => 144 | 10 => 80 | 11 => 208 | 12 => 48 | 13 => 176 | 14 => 112 | 15 => 240 | _ => 0
 have dB : ∀ idx:Fin 16,(B idx).natDegree=3*E.natDegree+f16 idx:=by
  rintro ⟨iv,hiv⟩
  match iv,hiv with
  | 0,_ => change (E ^ 3).natDegree=3*E.natDegree+0;rw [natDegree_pow];omega
  | 1,_ => change (E ^ 3*L).natDegree=3*E.natDegree+128;have:=meq (pow_ne_zero 3 en) ln (by rw [natDegree_pow]) dl;omega
  | 2,_ => change (E ^ 3*T).natDegree=3*E.natDegree+64;have:=meq (pow_ne_zero 3 en) tn (by rw [natDegree_pow]) dt;omega
  | 3,_ => change (E ^ 3*L*T).natDegree=3*E.natDegree+192;have:=meq (mul_ne_zero (pow_ne_zero 3 en) ln) tn (meq (pow_ne_zero 3 en) ln (by rw [natDegree_pow]) dl) dt;omega
  | 4,_ => change (E ^ 2*V).natDegree=3*E.natDegree+32;have:=meq (pow_ne_zero 2 en) vn (by rw [natDegree_pow]) dv;omega
  | 5,_ => change (E ^ 2*L*V).natDegree=3*E.natDegree+160;have:=meq (mul_ne_zero (pow_ne_zero 2 en) ln) vn (meq (pow_ne_zero 2 en) ln (by rw [natDegree_pow]) dl) dv;omega
  | 6,_ =>
   change (E ^ 2*T*V+E ^ 3*N*b).natDegree=3*E.natDegree+96
   have hl:(E ^ 2*T*V).natDegree=3*E.natDegree+96:=by have:=meq (mul_ne_zero (pow_ne_zero 2 en) tn) vn (meq (pow_ne_zero 2 en) tn (by rw [natDegree_pow]) dt) dv;omega
   have ht:(E ^ 3*N*b).natDegree<=3*E.natDegree+32:=(ml (ml (by rw [natDegree_pow]) dn) db.le).trans (by omega)
   rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];exact hl
  | 7,_ =>
   change (E ^ 2*L*T*V+(E ^ 3*L*N*b+E ^ 3*N*a)).natDegree=3*E.natDegree+224
   have hl:(E ^ 2*L*T*V).natDegree=3*E.natDegree+224:=by have:=meq (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 en) ln) tn) vn (meq (mul_ne_zero (pow_ne_zero 2 en) ln) tn (meq (pow_ne_zero 2 en) ln (by rw [natDegree_pow]) dl) dt) dv;omega
   have ht1:(E ^ 3*L*N*b).natDegree<=3*E.natDegree+160:=(ml (ml (ml (by rw [natDegree_pow]) dl.le) dn) db.le).trans (by omega)
   have ht2:(E ^ 3*N*a).natDegree<=3*E.natDegree+160:=(ml (ml (by rw [natDegree_pow]) dn) da.le).trans (by omega)
   have ht:=al ht1 ht2
   rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];exact hl
  | 8,_ => change (E*W).natDegree=3*E.natDegree+16;have:=meq en wn rfl dw;omega
  | 9,_ => change (E*L*W).natDegree=3*E.natDegree+144;have:=meq (mul_ne_zero en ln) wn (meq en ln rfl dl) dw;omega
  | 10,_ =>
   change (E*T*W+E ^ 3*N*g1).natDegree=3*E.natDegree+80
   have hl:(E*T*W).natDegree=3*E.natDegree+80:=by have:=meq (mul_ne_zero en tn) wn (meq en tn rfl dt) dw;omega
   have ht:(E ^ 3*N*g1).natDegree<=3*E.natDegree+32:=(ml (ml (by rw [natDegree_pow]) dn) dg1.le).trans (by omega)
   rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];exact hl
  | 11,_ =>
   change (E*L*T*W+(E ^ 3*L*N*g1+E ^ 3*N*d1)).natDegree=3*E.natDegree+208
   have hl:(E*L*T*W).natDegree=3*E.natDegree+208:=by have:=meq (mul_ne_zero (mul_ne_zero en ln) tn) wn (meq (mul_ne_zero en ln) tn (meq en ln rfl dl) dt) dw;omega
   have ht1:(E ^ 3*L*N*g1).natDegree<=3*E.natDegree+160:=(ml (ml (ml (by rw [natDegree_pow]) dl.le) dn) dg1.le).trans (by omega)
   have ht2:(E ^ 3*N*d1).natDegree<=3*E.natDegree+160:=(ml (ml (by rw [natDegree_pow]) dn) dd1.le).trans (by omega)
   have ht:=al ht1 ht2
   rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];exact hl
  | 12,_ =>
   change (V*W+E ^ 3*N*b*g1).natDegree=3*E.natDegree+48
   have hl:(V*W).natDegree=3*E.natDegree+48:=by have:=meq vn wn dv dw;omega
   have ht:(E ^ 3*N*b*g1).natDegree<=3*E.natDegree+32:=(ml (ml (ml (by rw [natDegree_pow]) dn) db.le) dg1.le).trans (by omega)
   rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];exact hl
  | 13,_ =>
   change (L*V*W+(E ^ 3*L*N*b*g1+E ^ 3*N*a*g1+E ^ 3*N*b*d1)).natDegree=3*E.natDegree+176
   have hl:(L*V*W).natDegree=3*E.natDegree+176:=by have:=meq (mul_ne_zero ln vn) wn (meq ln vn dl dv) dw;omega
   have ht1:(E ^ 3*L*N*b*g1).natDegree<=3*E.natDegree+160:=(ml (ml (ml (ml (by rw [natDegree_pow]) dl.le) dn) db.le) dg1.le).trans (by omega)
   have ht2:(E ^ 3*N*a*g1).natDegree<=3*E.natDegree+160:=(ml (ml (ml (by rw [natDegree_pow]) dn) da.le) dg1.le).trans (by omega)
   have ht3:(E ^ 3*N*b*d1).natDegree<=3*E.natDegree+160:=(ml (ml (ml (by rw [natDegree_pow]) dn) db.le) dd1.le).trans (by omega)
   have ht:=al (al ht1 ht2) ht3
   rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];exact hl
  | 14,_ =>
   change (T*V*W+(E*N*W*b+E ^ 2*N*V*g1+E ^ 3*N*T*b*g1+E ^ 3*N*a*d1+E ^ 3*N*b*g1*m)).natDegree=3*E.natDegree+112
   have hl:(T*V*W).natDegree=3*E.natDegree+112:=by have:=meq (mul_ne_zero tn vn) wn (meq tn vn dt dv) dw;omega
   have h1:(E*N*W*b).natDegree<=3*E.natDegree+96:=(ml (ml (ml le_rfl dn) dw.le) db.le).trans (by omega)
   have h2:(E ^ 2*N*V*g1).natDegree<=3*E.natDegree+96:=(ml (ml (ml (by rw [natDegree_pow]) dn) dv.le) dg1.le).trans (by omega)
   have h3:(E ^ 3*N*T*b*g1).natDegree<=3*E.natDegree+96:=(ml (ml (ml (ml (by rw [natDegree_pow]) dn) dt.le) db.le) dg1.le).trans (by omega)
   have h4:(E ^ 3*N*a*d1).natDegree<=3*E.natDegree+96:=(ml (ml (ml (by rw [natDegree_pow]) dn) da.le) dd1.le).trans (by omega)
   have h5:(E ^ 3*N*b*g1*m).natDegree<=3*E.natDegree+96:=(ml (ml (ml (ml (by rw [natDegree_pow]) dn) db.le) dg1.le) dm.le).trans (by omega)
   have ht:=al (al (al (al h1 h2) h3) h4) h5
   rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];exact hl
  | 15,_ =>
   change (L*T*V*W+(E*L*N*W*b+E*N*W*a+E ^ 2*L*N*V*g1+E ^ 2*N*V*d1+E ^ 3*L*N*T*b*g1+E ^ 3*L*N*a*d1+E ^ 3*L*N*b*g1*m+E ^ 3*N*T*a*g1+E ^ 3*N*T*b*d1+E ^ 3*N*a*d1*j+E ^ 3*N*a*g1*m+E ^ 3*N*b*d1*m+E ^ 3*N*b*g1*n)).natDegree=3*E.natDegree+240
   have hl:(L*T*V*W).natDegree=3*E.natDegree+240:=by have:=meq (mul_ne_zero (mul_ne_zero ln tn) vn) wn (meq (mul_ne_zero ln tn) vn (meq ln tn dl dt) dv) dw;omega
   have h1:(E*L*N*W*b).natDegree<=3*E.natDegree+224:=(ml (ml (ml (ml le_rfl dl.le) dn) dw.le) db.le).trans (by omega)
   have h2:(E*N*W*a).natDegree<=3*E.natDegree+224:=(ml (ml (ml le_rfl dn) dw.le) da.le).trans (by omega)
   have h3:(E ^ 2*L*N*V*g1).natDegree<=3*E.natDegree+224:=(ml (ml (ml (ml (by rw [natDegree_pow]) dl.le) dn) dv.le) dg1.le).trans (by omega)
   have h4:(E ^ 2*N*V*d1).natDegree<=3*E.natDegree+224:=(ml (ml (ml (by rw [natDegree_pow]) dn) dv.le) dd1.le).trans (by omega)
   have h5:(E ^ 3*L*N*T*b*g1).natDegree<=3*E.natDegree+224:=(ml (ml (ml (ml (ml (by rw [natDegree_pow]) dl.le) dn) dt.le) db.le) dg1.le).trans (by omega)
   have h6:(E ^ 3*L*N*a*d1).natDegree<=3*E.natDegree+224:=(ml (ml (ml (ml (by rw [natDegree_pow]) dl.le) dn) da.le) dd1.le).trans (by omega)
   have h7:(E ^ 3*L*N*b*g1*m).natDegree<=3*E.natDegree+224:=(ml (ml (ml (ml (ml (by rw [natDegree_pow]) dl.le) dn) db.le) dg1.le) dm.le).trans (by omega)
   have h8:(E ^ 3*N*T*a*g1).natDegree<=3*E.natDegree+224:=(ml (ml (ml (ml (by rw [natDegree_pow]) dn) dt.le) da.le) dg1.le).trans (by omega)
   have h9:(E ^ 3*N*T*b*d1).natDegree<=3*E.natDegree+224:=(ml (ml (ml (ml (by rw [natDegree_pow]) dn) dt.le) db.le) dd1.le).trans (by omega)
   have h10:(E ^ 3*N*a*d1*j).natDegree<=3*E.natDegree+224:=(ml (ml (ml (ml (by rw [natDegree_pow]) dn) da.le) dd1.le) dj.le).trans (by omega)
   have h11:(E ^ 3*N*a*g1*m).natDegree<=3*E.natDegree+224:=(ml (ml (ml (ml (by rw [natDegree_pow]) dn) da.le) dg1.le) dm.le).trans (by omega)
   have h12:(E ^ 3*N*b*d1*m).natDegree<=3*E.natDegree+224:=(ml (ml (ml (ml (by rw [natDegree_pow]) dn) db.le) dd1.le) dm.le).trans (by omega)
   have h13:(E ^ 3*N*b*g1*n).natDegree<=3*E.natDegree+224:=(ml (ml (ml (ml (by rw [natDegree_pow]) dn) db.le) dg1.le) dn0.le).trans (by omega)
   have ht:=al (al (al (al (al (al (al (al (al (al (al (al h1 h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13
   rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];exact hl
  | _+16,h => exact absurd h (by omega)
 have hY0 : ∀ col:Fin 16,yvec col=0:=by
  apply uCOC_256_gen yvec B pY
  ·intro idx
   by_cases h0:idx=0
   ·subst h0;exact pow_ne_zero 3 en
   ·have hpos:0 < f16 idx:=by revert idx h0;decide
    intro hz;have hd:=dB idx;rw [hz,natDegree_zero] at hd;omega
  ·intro i1 i2 hij
   dsimp only at hij;rw [dB i1,dB i2] at hij
   have hf_lt : ∀ k:Fin 16,f16 k < 256:=by decide
   have hfi:=hf_lt i1;have hfj:=hf_lt i2
   have hfeq:f16 i1=f16 i2:=by omega
   exact (show ∀ a b:Fin 16,f16 a=f16 b->a=b by decide) i1 i2 hfeq
  ·exact hrel2
 have back : ∀ d:ℕ,d ≤ 15->∀ r:Fin 16,r.val=15-d->xs r=0:=by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
   intro hd r hr
   have h0:=hY0 r
   dsimp only [yvec] at h0
   have hsum:(∑ s:Fin 16,M s r*xs s)=xs r:=by
    rw [Finset.sum_eq_single r]
    ·dsimp only [M];rw [M44_diag,one_mul]
    ·intro s _ hsr
     by_cases hlt:s.val < r.val
     ·dsimp only [M];rw [M44_upper a b d1 g1 j k m n t s r hlt,zero_mul]
     ·have hgt:r.val < s.val:=by
       by_contra! hle
       exact hsr (Fin.ext (by omega))
      have hxs:xs s=0:=ih (15-s.val) (by omega) (by omega) s (by omega)
      rw [hxs,mul_zero]
    ·intro h;exact absurd (Finset.mem_univ r) h
   rw [hsum] at h0;exact h0
 intro r;exact back (15-r.val) (by omega) r (by omega)
theorem uAz7_76_44_of_dw [IsAlgClosed F] (η : BF64 →+* F) {E p:F[X]} (en:E ≠ 0)
 (hp32:p.natDegree < E.natDegree+32)
 (hdw:(E ^ 2*linear η coW62+p ^ 2-C (η coh62)*p*E).natDegree=2*E.natDegree+16) :
 Independent44 E (E*linear η high6+p) (linear η low6):=by
 obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,
  dt,dv0,dw0,dn,an,bn,_,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
  ll,tt,rr,ss,_,_,eW,_,_,_,ej,_,em,en0,_,_,_,eh,_,_⟩:=uASq η
 set L:=linear η low6
 set R:=E*linear η high6+p
 have dl:L.natDegree=128:=udv η low6 7 ujt.1 ujt.2
 have dj:j.natDegree=0:=by rw [ej];exact natDegree_C _
 have dm:m.natDegree=0:=by rw [em];exact natDegree_C _
 have dn0:n.natDegree=0:=by rw [en0];exact natDegree_C _
 let V:=E*V₀ + p
 let W:=E ^ 2*W₀ + p ^ 2-h*p*E
 have v0n:V₀ ≠ 0:=by intro z;rw [z,natDegree_zero] at dv0;omega
 have w0n:W₀ ≠ 0:=by intro z;rw [z,natDegree_zero] at dw0;omega
 have dv:V.natDegree=E.natDegree+32:=by
  have h1:(E*V₀).natDegree=E.natDegree+32:=by rw [natDegree_mul en v0n,dv0]
  unfold V;rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];exact h1
 have dw:W.natDegree=2*E.natDegree+16:=by
  unfold W;rw [eW,eh];exact hdw
 let d1:=d-h*a
 let g1:=g-h*b
 have dd1:d1.natDegree=0:=
  Nat.eq_zero_of_le_zero ((natDegree_sub_le _ _).trans (max_le dd.le (natDegree_mul_le.trans (by omega))))
 have dg1:g1.natDegree=0:=
  Nat.eq_zero_of_le_zero ((natDegree_sub_le _ _).trans (max_le dg.le (natDegree_mul_le.trans (by omega))))
 have pa:udn256 a:=pa;have pb:udn256 b:=pb
 have pj:udn256 j:=pj;have pk:udn256 k:=pk
 have pm:udn256 m:=pm;have pn:udn256 n:=pn
 have pc:udn256 c:=pc;have pd:udn256 d:=pd
 have pg:udn256 g:=pg;have ph:udn256 h:=ph
 have pu:udn256 u:=pu;have pt:udn256 t:=pt
 have pd1:udn256 d1:=pd.sub (ph.mul pa)
 have pg1:udn256 g1:=pg.sub (ph.mul pb)
 let P:=V+(a*L+b*T)*E
 let Q:=W+(d1*L+g1*T)*E ^ 2
 have hP:P=R-c*E:=by dsimp only [P,R,V,L];rw [rr];ring
 have hQ:Q=R ^ 2-h*R*E-(u-h*c)*E ^ 2:=by
  dsimp only [Q,R,W,V,L,d1,g1];rw [add_pow_char _ _ 2,mul_pow,ss,rr];ring
 intro w rel
 let r0 (s:Fin 4):=(w 0 s) ^ 256+c*(w 1 s) ^ 256+u*(w 2 s) ^ 256+(h*u+h*c ^ 2+c*u)*(w 3 s) ^ 256
 let r1 (s:Fin 4):=(w 1 s) ^ 256+h*(w 2 s) ^ 256+(h ^ 2+h*c+u)*(w 3 s) ^ 256
 let r2 (s:Fin 4):=(w 2 s) ^ 256+(h+c)*(w 3 s) ^ 256
 let r3 (s:Fin 4):=(w 3 s) ^ 256
 have hr_eq : ∀ s:Fin 4,
  (w 0 s) ^ 256*E ^ 3+(w 1 s) ^ 256*R*E ^ 2+(w 2 s) ^ 256*R ^ 2*E+(w 3 s) ^ 256*R ^ 3=
  r0 s*E ^ 3+r1 s*(P*E ^ 2)+r2 s*(Q*E)+r3 s*(P*Q):=by
  intro s;clear_value R P Q L V W d1 g1
  have h2:(2:F[X])=0:=CharTwo.two_eq_zero
  have hR:R=P+c*E:=by linear_combination -hP
  have hR2:R ^ 2=Q+h*P*E+u*E ^ 2:=by linear_combination -hQ+h*E*hR
  have hP2:P ^ 2=Q+h*P*E+(u+c ^ 2)*E ^ 2:=by
   linear_combination (P+R-c*E)*hP+hR2-c*E*R*h2
  have hR3:R ^ 3=P*Q+(h+c)*Q*E+(h ^ 2+h*c+u)*P*E ^ 2+(h*u+h*c ^ 2+c*u)*E ^ 3:=by
   calc R ^ 3=R*R ^ 2:=by ring
    _=(P+c*E)*(Q+h*P*E+u*E ^ 2):=by rw [hR2,hR]
    _=P*Q+c*Q*E+h*E*P ^ 2+(h*c+u)*P*E ^ 2+c*u*E ^ 3:=by ring
    _=P*Q+c*Q*E+h*E*(Q+h*P*E+(u+c ^ 2)*E ^ 2)+(h*c+u)*P*E ^ 2+c*u*E ^ 3:=by rw [hP2]
    _=P*Q+(h+c)*Q*E+(h ^ 2+h*c+u)*P*E ^ 2+(h*u+h*c ^ 2+c*u)*E ^ 3:=by ring
  dsimp only [r0,r1,r2,r3]
  linear_combination (w 1 s) ^ 256*E ^ 2*hR+(w 2 s) ^ 256*E*hR2+(w 3 s) ^ 256*hR3
 have hL3:L ^ 3=L*T+j*T+(j ^ 2+k)*L+j*k:=by
  have:=g44_hL3 ll tt;clear_value L R P Q V W d1 g1;linear_combination this
 have hL_conv : ∀ (s:Fin 4->F[X]),
  s 0+s 1*L+s 2*L ^ 2+s 3*L ^ 3=
  (s 0+k*s 2+j*k*s 3)+(s 1+j*s 2+(j ^ 2+k)*s 3)*L +
   (s 2+j*s 3)*T+s 3*(L*T):=by
  intro s;clear_value L R P Q V W d1 g1;linear_combination s 2 * ll+s 3 * hL3
 let xs:Fin 16->F[X]:=fun idx => match idx.val with
  | 0 => r0 0+k*r0 2+j*k*r0 3 | 1 => r0 1+j*r0 2+(j ^ 2+k)*r0 3
  | 2 => r0 2+j*r0 3 | 3 => r0 3
  | 4 => r1 0+k*r1 2+j*k*r1 3 | 5 => r1 1+j*r1 2+(j ^ 2+k)*r1 3
  | 6 => r1 2+j*r1 3 | 7 => r1 3
  | 8 => r2 0+k*r2 2+j*k*r2 3 | 9 => r2 1+j*r2 2+(j ^ 2+k)*r2 3
  | 10 => r2 2+j*r2 3 | 11 => r2 3
  | 12 => r3 0+k*r3 2+j*k*r3 3 | 13 => r3 1+j*r3 2+(j ^ 2+k)*r3 3
  | 14 => r3 2+j*r3 3 | 15 => r3 3
  | _ => 0
 have hrel:(∑ idx:Fin 16,xs idx*A44 E L T V W a b d1 g1 idx)=0:=by
  have hs : ∀ s:Fin 4,
   (∑ i:Fin 4,(w i s) ^ 256*L ^ s.val*R ^ i.val*E ^ (3-i.val))=
   (r0 s*E ^ 3+r1 s*(P*E ^ 2)+r2 s*(Q*E)+r3 s*(P*Q))*L ^ s.val:=by
   intro s
   simp only [Fin.sum_univ_four,Fin.val_zero,Fin.val_one,Fin.val_two,
    show (3:Fin 4).val=3 by decide,Nat.sub_zero,show (3:ℕ)-1=2 by decide,
    show (3:ℕ)-2=1 by decide,Nat.sub_self,pow_zero,pow_one,mul_one,one_mul]
   rw [<- hr_eq s]
   generalize (w 0 s) ^ 256=a0;generalize (w 1 s) ^ 256=a1
   generalize (w 2 s) ^ 256=a2;generalize (w 3 s) ^ 256=a3
   generalize L ^ s.val=Ls;clear_value R
   ring
  rw [Finset.sum_comm] at rel
  simp_rw [hs] at rel
  simp only [Fin.sum_univ_four,Fin.val_zero,Fin.val_one,Fin.val_two,
   show (3:Fin 4).val=3 by decide,pow_zero,pow_one,mul_one] at rel
  have hsum_j :
   (r0 0+r0 1*L+r0 2*L ^ 2+r0 3*L ^ 3)*E ^ 3 +
   (r1 0+r1 1*L+r1 2*L ^ 2+r1 3*L ^ 3)*(P*E ^ 2) +
   (r2 0+r2 1*L+r2 2*L ^ 2+r2 3*L ^ 3)*(Q*E) +
   (r3 0+r3 1*L+r3 2*L ^ 2+r3 3*L ^ 3)*(P*Q)=0:=by
   clear_value L R P Q V W d1 g1 r0 r1 r2 r3
   linear_combination rel
  rw [hL_conv r0,hL_conv r1,hL_conv r2,hL_conv r3] at hsum_j
  have hA : ∀ idx:Fin 16,A44 E L T V W a b d1 g1 idx=
   match idx.val with
   | 0 => E ^ 3 | 1 => L*E ^ 3 | 2 => T*E ^ 3 | 3 => L*T*E ^ 3
   | 4 => P*E ^ 2 | 5 => L*P*E ^ 2 | 6 => T*P*E ^ 2 | 7 => L*T*P*E ^ 2
   | 8 => Q*E | 9 => L*Q*E | 10 => T*Q*E | 11 => L*T*Q*E
   | 12 => P*Q | 13 => L*(P*Q) | 14 => T*(P*Q) | 15 => L*T*(P*Q) | _ => 0:=by
   intro idx;rfl
  simp_rw [hA]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,add_zero,xs]
  clear_value L R P Q V W d1 g1 r0 r1 r2 r3
  set s00:=r0 0+k*r0 2+j*k*r0 3;set s01:=r0 1+j*r0 2+(j ^ 2+k)*r0 3
  set s02:=r0 2+j*r0 3;set s03:=r0 3
  set s10:=r1 0+k*r1 2+j*k*r1 3;set s11:=r1 1+j*r1 2+(j ^ 2+k)*r1 3
  set s12:=r1 2+j*r1 3;set s13:=r1 3
  set s20:=r2 0+k*r2 2+j*k*r2 3;set s21:=r2 1+j*r2 2+(j ^ 2+k)*r2 3
  set s22:=r2 2+j*r2 3;set s23:=r2 3
  set s30:=r3 0+k*r3 2+j*k*r3 3;set s31:=r3 1+j*r3 2+(j ^ 2+k)*r3 3
  set s32:=r3 2+j*r3 3;set s33:=r3 3
  clear_value s00 s01 s02 s03 s10 s11 s12 s13 s20 s21 s22 s23 s30 s31 s32 s33
  linear_combination hsum_j
 have pw (z:F[X]):udn256 (z ^ 256):=⟨z,rfl⟩
 have pc2:udn256 (c ^ 2):=by rw [pow_two];exact pc.mul pc
 have ph2:udn256 (h ^ 2):=by rw [pow_two];exact ph.mul ph
 have pj2:udn256 (j ^ 2):=by rw [pow_two];exact pj.mul pj
 have pr0 (s:Fin 4):udn256 (r0 s):=(((pw _).add (pc.mul (pw _))).add (pu.mul (pw _))).add
  ((((ph.mul pu).add (ph.mul pc2)).add (pc.mul pu)).mul (pw _))
 have pr1 (s:Fin 4):udn256 (r1 s):=((pw _).add (ph.mul (pw _))).add
  (((ph2.add (ph.mul pc)).add pu).mul (pw _))
 have pr2 (s:Fin 4):udn256 (r2 s):=(pw _).add ((ph.add pc).mul (pw _))
 have pr3 (s:Fin 4):udn256 (r3 s):=pw _
 have pxs : ∀ idx:Fin 16,udn256 (xs idx):=by
  rintro ⟨iv,hiv⟩
  match iv,hiv with
  | 0,_ => exact ((pr0 0).add (pk.mul (pr0 2))).add ((pj.mul pk).mul (pr0 3))
  | 1,_ => exact ((pr0 1).add (pj.mul (pr0 2))).add ((pj2.add pk).mul (pr0 3))
  | 2,_ => exact (pr0 2).add (pj.mul (pr0 3))
  | 3,_ => exact pr0 3
  | 4,_ => exact ((pr1 0).add (pk.mul (pr1 2))).add ((pj.mul pk).mul (pr1 3))
  | 5,_ => exact ((pr1 1).add (pj.mul (pr1 2))).add ((pj2.add pk).mul (pr1 3))
  | 6,_ => exact (pr1 2).add (pj.mul (pr1 3))
  | 7,_ => exact pr1 3
  | 8,_ => exact ((pr2 0).add (pk.mul (pr2 2))).add ((pj.mul pk).mul (pr2 3))
  | 9,_ => exact ((pr2 1).add (pj.mul (pr2 2))).add ((pj2.add pk).mul (pr2 3))
  | 10,_ => exact (pr2 2).add (pj.mul (pr2 3))
  | 11,_ => exact pr2 3
  | 12,_ => exact ((pr3 0).add (pk.mul (pr3 2))).add ((pj.mul pk).mul (pr3 3))
  | 13,_ => exact ((pr3 1).add (pj.mul (pr3 2))).add ((pj2.add pk).mul (pr3 3))
  | 14,_ => exact (pr3 2).add (pj.mul (pr3 3))
  | 15,_ => exact pr3 3
  | _+16,h => exact absurd h (by omega)
 have hz:=grid44_core en dl dt dn dv dw da db dd1 dg1 dj dm dn0 pa pb pd1 pg1 pj pk pm pn pt ll tt xs pxs hrel
 have un_L : ∀ s:Fin 4->F[X],
  s 0+k*s 2+j*k*s 3=0->s 1+j*s 2+(j ^ 2+k)*s 3=0->
  s 2+j*s 3=0->s 3=0->∀ q:Fin 4,s q=0:=by
  intro s h0 h1 h2' h3 q
  simp only [h3,mul_zero,add_zero] at h2'
  simp only [h3,h2',mul_zero,add_zero] at h1 h0
  fin_cases q <;> assumption
 have hr3 : ∀ q,r3 q=0:=un_L r3 (hz 12) (hz 13) (hz 14) (hz 15)
 have hr2 : ∀ q,r2 q=0:=un_L r2 (hz 8) (hz 9) (hz 10) (hz 11)
 have hr1 : ∀ q,r1 q=0:=un_L r1 (hz 4) (hz 5) (hz 6) (hz 7)
 have hr0 : ∀ q,r0 q=0:=un_L r0 (hz 0) (hz 1) (hz 2) (hz 3)
 intro i_idx j_idx
 have w3:w 3 j_idx=0:=eq_zero_of_pow_eq_zero (hr3 j_idx)
 have w2:w 2 j_idx=0:=by
  have h:=hr2 j_idx;simp only [r2,w3,zero_pow (by decide:(256:ℕ) ≠ 0),mul_zero,add_zero] at h
  exact eq_zero_of_pow_eq_zero h
 have w1:w 1 j_idx=0:=by
  have h:=hr1 j_idx;simp only [r1,w3,w2,zero_pow (by decide:(256:ℕ) ≠ 0),mul_zero,add_zero] at h
  exact eq_zero_of_pow_eq_zero h
 have w0:w 0 j_idx=0:=by
  have h:=hr0 j_idx;simp only [r0,w3,w2,w1,zero_pow (by decide:(256:ℕ) ≠ 0),mul_zero,add_zero] at h
  exact eq_zero_of_pow_eq_zero h
 fin_cases i_idx <;> assumption
end Grid44
end G5Gap8Grid44
/-!
## Part 5b: Patch 2(b) (`gap = 8` `W.natDegree < 2*e + 16` -> `Independent35`, `= 2*e + 16` -> `Grid44`)
and Patch 3 (`gap = 16` `W.natDegree + 32 ≤ 2*e` -> `AddPoly` shift `c' = e`)!
-/
section Patch23_G387
variable {F : Type} [Field F] [CharP F 2]
private def uAVr4_62 {K:Type} [Field K] (h w₀ w₁ w₂ w₃ w₄ : K):K:=
 (((w₀ ^ 2+h ^ 2*w₁) ^ 2+h ^ 6*w₂) ^ 2+h ^ 14*w₃) ^ 2+h ^ 30*w₄
private theorem uBUc_62 :
 uAVr4_62 coh62 (atIndex coW62 0) (atIndex coW62 1) (atIndex coW62 2)
  (atIndex coW62 3) (atIndex coW62 4) ≠ 0:=by decide +kernel
private theorem uD0y4_62 (h x₀ x₁ x₂ x₃ : F) :
 uAVr4_62 h (h*x₀) (x₀ ^ 2+h*x₁) (x₁ ^ 2+h*x₂) (x₂ ^ 2+h*x₃) (x₃ ^ 2)=0:=by
 unfold uAVr4_62
 have h1:(h*x₀) ^ 2+h ^ 2*(x₀ ^ 2+h*x₁)=h ^ 3*x₁:=by
  rw [mul_pow,mul_add,<- add_assoc,CharTwo.add_self_eq_zero];ring
 have h2:(h ^ 3*x₁) ^ 2+h ^ 6*(x₁ ^ 2+h*x₂)=h ^ 7*x₂:=by
  rw [mul_pow,<- pow_mul,show 3*2=6 by decide,mul_add,<- add_assoc,CharTwo.add_self_eq_zero];ring
 have h3:(h ^ 7*x₂) ^ 2+h ^ 14*(x₂ ^ 2+h*x₃)=h ^ 15*x₃:=by
  rw [mul_pow,<- pow_mul,show 7*2=14 by decide,mul_add,<- add_assoc,CharTwo.add_self_eq_zero];ring
 rw [h1,h2,h3,mul_pow,<- pow_mul,show 15*2=30 by decide,CharTwo.add_self_eq_zero]
private theorem uCb4_62_loc (η : BF64 →+* F) (A:F[X]) (da:A.natDegree<=8) :
 0 < (linear η coW62+A ^ 2-C (η coh62)*A).natDegree:=by
 by_contra! lo
 have step (n:ℕ) : η (atIndex coW62 n)=(A ^ 2).coeff (2 ^ n) + η coh62*A.coeff (2 ^ n):=by
  have hi:=coeff_eq_zero_of_natDegree_lt (lo.trans_lt (show 0 < 2 ^ n by positivity))
  rw [coeff_sub,coeff_add,uek,coeff_C_mul] at hi
  rw [sub_eq_add_neg,CharTwo.neg_eq,add_assoc] at hi
  exact (eq_neg_of_add_eq_zero_left hi).trans (CharTwo.neg_eq _)
 have s0 : η (atIndex coW62 0)=η coh62*A.coeff 1:=by
  have h:=step 0;rw [pow_zero,uAry] at h;simpa using h
 have s1 : η (atIndex coW62 1)=(A.coeff 1) ^ 2 + η coh62*A.coeff 2:=by
  have h:=step 1;rw [pow_one,uAry] at h;simpa using h
 have s2 : η (atIndex coW62 2)=(A.coeff 2) ^ 2 + η coh62*A.coeff 4:=by
  have h:=step 2;rw [show (2:ℕ) ^ 2=4 by decide,uAry] at h;simpa using h
 have s3 : η (atIndex coW62 3)=(A.coeff 4) ^ 2 + η coh62*A.coeff 8:=by
  have h:=step 3;rw [show (2:ℕ) ^ 3=8 by decide,uAry] at h;simpa using h
 have s4 : η (atIndex coW62 4)=(A.coeff 8) ^ 2:=by
  have h:=step 4
  have hA16:A.coeff 16=0:=coeff_eq_zero_of_natDegree_lt (by omega)
  rw [show (2:ℕ) ^ 4=16 by decide,hA16,uAry] at h;simpa using h
 have hv : η (uAVr4_62 coh62 (atIndex coW62 0) (atIndex coW62 1) (atIndex coW62 2)
  (atIndex coW62 3) (atIndex coW62 4))=0:=by
  simp only [uAVr4_62,map_add,map_mul,map_pow,s0,s1,s2,s3,s4]
  exact uD0y4_62 (η coh62) (A.coeff 1) (A.coeff 2) (A.coeff 4) (A.coeff 8)
 exact (map_ne_zero η).mpr uBUc_62 hv
private theorem uBko_62_loc (η : BF64 →+* F) {e p:F[X]} (en:e ≠ 0)
 (dp:p.natDegree<=e.natDegree+8) :
 2*e.natDegree < (e ^ 2*linear η coW62+p ^ 2-C (η coh62)*p*e).natDegree:=by
 by_cases he:0 < e.natDegree
 ·obtain ⟨A,B,bl,ef⟩:=uASy e p he
  have da:=uBCZ A B e p _ en dp bl.le ef
  have o:=uCb4_62_loc η A da
  have nz:linear η coW62+A ^ 2-C (η coh62)*A ≠ 0:=by
   intro z;rw [z,natDegree_zero] at o;omega
  have h:=natDegree_mul (pow_ne_zero 2 en) nz
  rw [natDegree_pow] at h
  have t:(B ^ 2-C (η coh62)*B*e).natDegree<=2*e.natDegree:=by
   apply (natDegree_sub_le _ _).trans
   rw [natDegree_pow]
   exact max_le (by omega)
    (natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega)))
  have eq' : e ^ 2*linear η coW62+p ^ 2-C (η coh62)*p*e=
   e ^ 2*(linear η coW62+A ^ 2-C (η coh62)*A)+(B ^ 2-C (η coh62)*B*e):=by
   rw [<- ef,add_pow_char _ _ 2];ring
  rw [eq',natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
 ·have de:e.natDegree=0:=by omega
  set c:F:=e.coeff 0
  have he0:e=C c:=eq_C_of_natDegree_eq_zero de
  have hc:c ≠ 0:=by intro z;apply en;rw [he0,z,map_zero]
  let A:F[X]:=C c⁻¹ * p
  have ef:e*A=p:=by
   dsimp only [A];rw [he0,<- mul_assoc,<- map_mul,mul_inv_cancel₀ hc,map_one,one_mul]
  have da:A.natDegree<=8:=(natDegree_C_mul_le _ _).trans (by omega)
  have o:=uCb4_62_loc η A da
  have nz:linear η coW62+A ^ 2-C (η coh62)*A ≠ 0:=by
   intro z;rw [z,natDegree_zero] at o;omega
  have h:=natDegree_mul (pow_ne_zero 2 en) nz
  have eq' : e ^ 2*linear η coW62+p ^ 2-C (η coh62)*p*e=
   e ^ 2*(linear η coW62+A ^ 2-C (η coh62)*A):=by
   rw [<- ef];ring
  rw [eq',h];omega
theorem uAuI76_35_gap8_lt [IsAlgClosed F] (η : BF64 →+* F) {e p:F[X]} (en:e ≠ 0)
 (gap:p.natDegree=e.natDegree+8)
 (hdw_lt:(e ^ 2*linear η coW62+p ^ 2-C (η coh62)*p*e).natDegree < 2*e.natDegree+16) :
 Independent35 e (e*linear η high6+p) (linear η low6):=by
 intro a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3 a4 b4 c4 rel
 obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,
  dt,dv0,dw0,dn,an,bn,_,da,db,dd,dg,dh,
  pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
  ll,tt,rr,ss,_,hV0,hW0,hN,ha,hb,_,_,_,_,_,hd,hg,hh,_,_⟩:=uASq η
 set L:=linear η low6 with hL_eq
 set R:=e*linear η high6+p with hR_eq
 have dl:L.natDegree=128:=udv η low6 7 ujt.1 ujt.2
 set V:=e*V₀ + p with hV_eq
 set W:=e ^ 2*W₀ + p ^ 2-h*p*e with hW_eq
 have dv:V.natDegree=e.natDegree+32:=by
  have j0:=natDegree_mul en (ndne dv0 (by decide))
  rw [hV_eq,natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
 have hw_lo:2*e.natDegree < W.natDegree:=by
  rw [hW_eq,hW0,hh];exact uBko_62_loc η en gap.le
 have hw_lt:W.natDegree < 2*e.natDegree+16:=by
  rw [hW_eq,hW0,hh];exact hdw_lt
 have vn:=ndne dv (by omega)
 have wn:W ≠ 0:=by intro z;rw [z,natDegree_zero] at hw_lo;omega
 have rv:R=V+(a*L+b*T+c)*e:=by
  rw [hR_eq,hV_eq,hL_eq];rw [rr];ring
 have rw0:R ^ 2=W+h*(V*e)+(d*L+g*T+u)*e ^ 2:=by
  rw [hR_eq,hW_eq,hV_eq,hL_eq];rw [add_pow_char _ _ 2,mul_pow,ss];ring
 let σ : BF64 →+* F[X]:=C.comp η
 have detn:a*g+b*d ≠ 0:=by
  rw [ha,hg,hb,hd]
  change σ coa62 * σ cog62 + σ cob62 * σ cod62 ≠ 0
  rw [<- map_mul,<- map_mul,<- map_add]
  exact C_ne_zero.mpr ((map_ne_zero η).mpr det62_ne)
 let α1:F[X]:=C (η coc1_62)
 let α2:F[X]:=C (η coc2_62)
 have hα1_udn:udn α1:=u34_35 (η coc1_62)
 have h0_udn:udn (0:F[X]):=⟨0,by simp⟩
 let N0p:=linear η coN0p62
 have dN0p:N0p.natDegree=8:=udv η coN0p62 3 (by decide) (by decide +kernel)
 have hNrel:N=α1*V₀ + α2*W₀ + N0p:=by
  rw [hN,hV0,hW0]
  change ucw.leval σ coN62 Polynomial.X=_
  rw [rowN0p62,ucw.lplus,ucw.lplus,ucw.lscale,ucw.lscale]
  rfl
 have dα1 : α1.natDegree=0:=natDegree_C _
 have dα2 : α2.natDegree=0:=natDegree_C _
 have α2n : α2 ≠ 0:=C_ne_zero.mpr ((map_ne_zero η).mpr coc2_ne)
 have hQeq:N*e ^ 2 + α1*(V*e)+0*W=α2*W₀ * e ^ 2+(N0p*e ^ 2 + α1*p*e):=by
  rw [hNrel,hV_eq,zero_mul,add_zero]
  have h2:(2:F[X])=0:=CharTwo.two_eq_zero
  linear_combination α1*e ^ 2*V₀ * h2
 have dq:(N*e ^ 2 + α1*(V*e)+0*W).natDegree=2*e.natDegree+16:=by
  rw [hQeq]
  have dA:(α2*W₀ * e ^ 2).natDegree=2*e.natDegree+16:=by
   have w0n:=ndne dw0 (by decide)
   rw [natDegree_mul (mul_ne_zero α2n w0n) (pow_ne_zero 2 en),natDegree_mul α2n w0n,
    dα2,dw0,natDegree_pow];omega
  have dB1:(N0p*e ^ 2).natDegree<=2*e.natDegree+8:=
   natDegree_mul_le.trans (by rw [dN0p,natDegree_pow];omega)
  have dB2:(α1*p*e).natDegree<=2*e.natDegree+8:=
   natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  have dB:(N0p*e ^ 2 + α1*p*e).natDegree<=2*e.natDegree+8:=
   (natDegree_add_le _ _).trans (max_le dB1 dB2)
  rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];exact dA
 have qn:=ndne dq (by omega)
 exact uBAw35 en dl dt (V:=V) (W:=W) (c1:=α1) (c2:=0)
  (v:=2*e.natDegree+32) (w:=W.natDegree) (r:=2*e.natDegree+16)
  (by omega) rfl dn dq vn wn qn
  rfl hw_lo (by omega) (by omega)
  (by omega) (by omega) (by omega)
  (by omega) (by omega)
  an detn da db dd dg dh
  pa pb pj pk pm pn pc pd pg ph pu pt hα1_udn h0_udn
  ll tt rv rw0 a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3 a4 b4 c4 rel
/-- Patch 3: At `gap = 16`, either `Independent34`, or `47 ≤ e.natDegree ∧ u56`,
or `32 ≤ e.natDegree ≤ 46` with an `AddPoly` shift `U'` of degree `≤ 16` reducing `p` to degree `≤ e.natDegree`! -/
theorem uDPm76_34_g5 [IsAlgClosed F] (η : BF64 →+* F) {e p:F[X]} (en:e ≠ 0) (cop:IsCoprime p e)
 (he:0 < e.natDegree) (gap:p.natDegree=e.natDegree+16) :
 Independent34 e (e*linear η high6+p) (linear η low6)\/
  (47<=e.natDegree/\u56 e (e*linear η high6+p) (linear η low6))\/
  (32<=e.natDegree/\e.natDegree<=46/\
   ∃ U' p' : F[X],AddPoly U'/\U'.natDegree ≤ 16/\p'.natDegree ≤ e.natDegree/\p=e*U' + p'):=by
 obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,
  dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
  ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=uASq η
 let L:=linear η low6;let R:=e*linear η high6+p
 have dl:L.natDegree=128:=udv η low6 7 ujt.1 ujt.2
 have dj:j.natDegree=0:=by rw [ej,natDegree_C]
 have wt:=pow_ne_zero 2 en
 have e2:=natDegree_pow e 2
 let V:=e*V₀ + p
 have nz:V₀ ≠ 0:=by intro z;rw [z,natDegree_zero] at dv0;omega
 have dv:V.natDegree=e.natDegree+32:=by
  have k:=natDegree_mul en nz;unfold V
  rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
 have vn:V ≠ 0:=by intro z;rw [z,natDegree_zero] at dv;omega
 let W₁:=e ^ 2*W₀ + p ^ 2-h*p*e
 have ds:W₁.natDegree<=2*e.natDegree+32:=by
  unfold W₁;have:=natDegree_pow p 2
  apply (natDegree_sub_le _ _).trans
  exact max_le ((natDegree_add_le _ _).trans (max_le
   (natDegree_mul_le.trans (by omega)) (by omega)))
   (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
 have dve:=natDegree_mul vn en
 obtain ⟨B,J,dB,dJ,lw,ne,nu⟩:=uAt5 W₁ (V*e) (e ^ 2) (by omega) (by omega) (by omega)
 let W:=W₁ - B*(V*e)-J*e ^ 2
 have nw:W.natDegree<=2*e.natDegree+32:=lw.trans ds
 change W.natDegree ≠ (V*e).natDegree at ne
 change W.natDegree ≠ (e ^ 2).natDegree at nu
 have pv:V=e*linear η coV62+p:=by rw [<- eV]
 have pw:W=e ^ 2*linear η coW62+p ^ 2-C (η coh62)*p*e-B*(V*e)-J*e ^ 2:=by
  rw [<- eW,<- eh]
 have rv:R=V+(a*L+b*T+c)*e:=by unfold V L R;rw [rr];ring
 have rw0:R ^ 2=W+(h+B)*(V*e)+(d*L+g*T+(u+J))*e ^ 2:=by
  unfold W W₁ V L R;rw [add_pow_char _ _ 2,mul_pow,ss];ring
 have ph' : udn (h+B):=u2Q ph (u6g dB)
 have pu' : udn (u+J):=u2Q pu (u6g dJ)
 have dh' : (h+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
 obtain ⟨U,Rm,rl,eq⟩:=uASy e p he
 have rn:Rm ≠ 0:=by
  intro z
  have nd:e ∣ p:=⟨U,by rw [<- eq,z,zero_add]⟩
  have uni:=cop.isUnit_of_dvd' nd (dvd_refl e)
  have:=natDegree_eq_zero_of_isUnit uni
  omega
 let H:=C (η coh62)+B
 let P:=linear η coW62+U ^ 2-C (η coh62)*U-B*(linear η coV62+U)-J
 have idW:W=e ^ 2*P+(Rm ^ 2-H*Rm*e):=by
  rw [pw,pv,<- eq,add_pow_char _ _ 2];unfold H P;ring
 have dhH:H.natDegree=0:=
  Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le (natDegree_C _).le dB.le))
 have dvR:(Rm ^ 2-H*Rm*e).natDegree < 2*e.natDegree:=by
  have dn0:=(natDegree_mul_le (p:=H*Rm) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
  apply lt_of_le_of_lt (natDegree_sub_le _ _)
  rw [natDegree_pow];omega
 have hP0_Hne:W.natDegree < 2*e.natDegree->P=0/\H ≠ 0/\W.natDegree=Rm.natDegree+e.natDegree:=by
  intro hlt
  have pz:P=0:=by
   by_contra hp
   have d0:=natDegree_mul (pow_ne_zero 2 en) hp
   rw [natDegree_pow] at d0
   rw [idW,natDegree_add_eq_left_of_natDegree_lt (by omega)] at hlt
   omega
  have hz:H ≠ 0:=by
   intro hz0
   have eb0:B=C (η coh62):=by
    rw [eq_neg_of_add_eq_zero_right hz0,CharTwo.neg_eq]
   have q:linear η coW62+C (η coh62)*linear η coV62+0*linear η coT62+J+U ^ 2=0:=by
    unfold P at pz;rw [eb0] at pz
    simp only [sub_eq_add_neg,CharTwo.neg_eq] at pz
    linear_combination pz-C (η coh62)*U*CharTwo.two_eq_zero (R:=F[X])
   have ds0:(U ^ 2).derivative=0:=by
    rw [pow_two,derivative_mul,mul_comm U,CharTwo.add_self_eq_zero]
   have de0:=congrArg derivative q
   rw [derivative_add,ds0,add_zero,derivative_add,eq_C_of_natDegree_eq_zero dJ,
    derivative_C,add_zero,map_zero] at de0
   apply uBNv η 0 natDegree_zero _ de0
   rw [add_zero,<- map_mul,<- map_mul,<- map_sub,<- map_sub]
   exact C_ne_zero.mpr ((map_ne_zero η).mpr (by rw [CharTwo.sub_eq_add];decide +kernel))
  have hR2:(Rm ^ 2).natDegree=2*Rm.natDegree:=natDegree_pow Rm 2
  have hHRe:(H*Rm*e).natDegree=Rm.natDegree+e.natDegree:=by
   rw [natDegree_mul (mul_ne_zero hz rn) en,natDegree_mul hz rn,dhH,zero_add]
  have hWd:W.natDegree=Rm.natDegree+e.natDegree:=by
   rw [idW,pz,mul_zero,zero_add,natDegree_sub_eq_right_of_natDegree_lt (by omega),hHRe]
  exact ⟨pz,hz,hWd⟩
 have hWlo:e.natDegree<=W.natDegree:=by
  by_cases hlt:W.natDegree < 2*e.natDegree
  ·have:=(hP0_Hne hlt).2.2;omega
  ·omega
 have wn:W ≠ 0:=by intro wz;rw [wz,natDegree_zero] at hWlo;omega
 by_cases big:2*e.natDegree < W.natDegree+32
 ·left
  exact uBAw34 en dl dt (V:=V) (W:=W) rfl rfl dn vn wn (by omega) (by omega) big
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   da db dd dg dh' pa pb pj pk pm pn pc pd pg ph' pu' pt ll tt rv rw0
 ·have hlt2e:W.natDegree < 2*e.natDegree:=by omega
  obtain ⟨pz,hz,hWd⟩:=hP0_Hne hlt2e
  by_cases h47:47<=e.natDegree
  ·right;left;refine ⟨h47,?_⟩
   have D:b*(h+B)-g ≠ 0:=by
    intro z
    have eq0:=sub_eq_zero.mp z
    rw [eb,eg] at eq0
    have big':=uBkm η he gap.le eq0
    have eq' : e ^ 2*linear η coW62+p ^ 2-C (η coh62)*p*e -
     ((h+B)-C (η coh62))*(e*linear η coV62+p)*e=W+J*e ^ 2:=by
     rw [<- eh,pw,pv,<- eh];ring
    rw [eq'] at big'
    have t0:(W+J*e ^ 2).natDegree<=2*e.natDegree:=
     (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
    omega
   exact uAz6 en dl dt dv (W:=W) (by omega) (by decide) (by decide)
    bn D da db dd dg dh' dj pa pb pj pk pc pd pg ph' pu' ll rv rw0
  ·right;right
   have he32:32<=e.natDegree:=by omega
   have he46:e.natDegree<=46:=by omega
   have dU:U.natDegree=16:=by
    have hu0:U ≠ 0:=by
     intro hUz;rw [hUz,mul_zero,add_zero] at eq;rw [<- eq] at gap;omega
    have hm:=natDegree_mul en hu0
    rw [<- eq,natDegree_add_eq_right_of_natDegree_lt (by omega),hm] at gap;omega
   set h0:F:=H.coeff 0
   set b0:F:=B.coeff 0
   set j0:F:=J.coeff 0
   have hH_C:H=C h0:=eq_C_of_natDegree_eq_zero dhH
   have hB_C:B=C b0:=eq_C_of_natDegree_eq_zero dB
   have hJ_C:J=C j0:=eq_C_of_natDegree_eq_zero dJ
   have hh0:h0 ≠ 0:=by intro z;apply hz;rw [hH_C,z,map_zero]
   have hEq:U ^ 2+C h0*U=linear η coW62+C b0*linear η coV62+C j0:=by
    have hP' : P=0:=pz
    unfold P at hP'
    rw [<- hH_C,<- hB_C,<- hJ_C];unfold H
    linear_combination (norm:=(ring_nf;try simp only [show (2:F[X])=0 from CharTwo.two_eq_zero,show (4:F[X])=0 by rw [show (4:F[X])=2*2 by norm_num,CharTwo.two_eq_zero,mul_zero],mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero])) hP'
   have hU_pow2 : ∀ m:ℕ,1 ≤ m->(∀ k,m ≠ 2 ^ k)->U.coeff m=0:=by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
     intro hm1 hnp
     have hcm:=congrArg (fun q:F[X] => q.coeff m) hEq
     simp only [coeff_add,coeff_C_mul] at hcm
     rw [linear_coeff_not_pow2_64 η coW62 m hnp,linear_coeff_not_pow2_64 η coV62 m hnp,
      coeff_C_ne_zero (by omega),mul_zero,add_zero,add_zero] at hcm
     by_cases hodd:m % 2=1
     ·have hm_eq:m=2*(m / 2)+1:=by omega
      have hsq:(U ^ 2).coeff m=0:=by rw [hm_eq];exact coeff_sq_odd_64 U (m / 2)
      rw [hsq,zero_add] at hcm
      exact (mul_eq_zero.mp hcm).resolve_left hh0
     ·have hm_eq:m=2*(m / 2):=by omega
      have hq_np : ∀ k,m / 2 ≠ 2 ^ k:=by
       intro k heq;exact hnp (k+1) (by rw [pow_succ',<- heq];omega)
      have hUq:U.coeff (m / 2)=0:=ih (m / 2) (by omega) (by omega) hq_np
      have hsq:(U ^ 2).coeff m=0:=by
       rw [hm_eq,coeff_sq_even_64,hUq,zero_pow (by decide)]
      rw [hsq,zero_add] at hcm
      exact (mul_eq_zero.mp hcm).resolve_left hh0
   let U':=U-C (U.coeff 0)
   let p':=Rm+C (U.coeff 0)*e
   have hU'_deg:U'.natDegree<=16:=
    (natDegree_sub_le _ _).trans (max_le dU.le (by rw [natDegree_C];omega))
   have hU'_0:U'.coeff 0=0:=by unfold U';simp
   have hU'_pow2 : ∀ m:ℕ,1 ≤ m->(∀ k,m ≠ 2 ^ k)->U'.coeff m=0:=by
    intro m hm1 hnp
    unfold U';rw [coeff_sub,hU_pow2 m hm1 hnp,coeff_C_ne_zero (by omega),sub_zero]
   have hU'_add:AddPoly U':=addPoly_of_pow2_deg U' 4 (by omega) hU'_0 hU'_pow2
   have hp'_deg:p'.natDegree<=e.natDegree:=
    (natDegree_add_le _ _).trans (max_le rl.le (natDegree_C_mul_le _ _))
   have hp_eq:p=e*U' + p':=by rw [<- eq];unfold U' p';ring
   exact ⟨he32,he46,U',p',hU'_add,hU'_deg,hp'_deg,hp_eq⟩
private theorem rect256_g5 {S:Source F}
 {a b c d A B C D T U:ℕ} (u:Axis S a b c d T) (v:Axis S A B C D U)
 (m n k r M j q:ℕ) (t:T=2 ^ j*(k+1)) (t' : U=q*(k+1)) (odd:Odd q)
 (small:n < 2 ^ j) (rp:0 < r) (rl:r<=S.ℓ)
 (high:m*(d+T)+n*(D+U)+k < (M+1)*r)
 (count:(m*c+n*C+k+1)*r < (m+1)*(n+1)*(k+1)):Cut S M:=by
 apply grid u v (flat S) m n 0 k r M rp rl _ (by simpa using high) (by simpa using count)
 rintro ⟨i,l,w,x⟩ ⟨i',l',w',x'⟩ eq
 simp only [t,t',mul_zero,add_zero,<- mul_assoc,<- add_mul] at eq
 have ex:=congrArg (fun b:ℕ => b % (k+1)) eq
 rw [Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,
  Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt x'.isLt] at ex
 rw [ex] at eq
 replace eq:=Nat.eq_of_mul_eq_mul_right (show 0 < k+1 by omega) (Nat.add_right_cancel eq)
 have code:l.val*q ≡ l'.val*q [MOD 2 ^ j]:=by
  have e:=congrArg (fun b:ℕ => b % (2 ^ j)) eq
  rw [Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right] at e;exact e
 have ll:=Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_right_of_coprime
  ((Nat.coprime_two_left.mpr odd).pow_left j) code) (by omega) (by omega)
 rw [ll] at eq
 have ii:=Nat.eq_of_mul_eq_mul_right (by positivity:0 < 2 ^ j) (Nat.add_right_cancel eq)
 ext <;> dsimp only <;> omega
private theorem u4e_shift_64 {S:Source F} {h l p h' p' : F[X]}
 (f:Frame S 256 8192 h l p) (hh' : AddPoly h') (ej' : S.J=S.e*h' + p')
 (c' : ℕ) (cc' : max S.e.natDegree p'.natDegree<=c') :
 Packed S 1 0 c' (1:F[X])/\Packed S 1 0 c' h':=by
 have e0:Packed S 1 0 c' (1:F[X]):=by
  refine ⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans cc'),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw [map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c' h':=by
  refine ⟨here S.e*C h' - here p',?_,?_⟩
  ·apply (natDegree_sub_le _ _).trans
   apply le_trans _ cc'
   exact max_le (natDegree_mul_le.trans (by rw [natDegree_C,add_zero];exact (here_deg S.e).trans (le_max_left _ _)))
    ((here_deg p').trans (le_max_right _ _))
  ·intro R _ _ σ x y nil hJ hU he
   rw [ej',eval₂_add,eval₂_mul] at hJ
   simp only [pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
   change S.e.eval₂ σ x*(h'.eval₂ σ (x+y))=_
   rw [hh' R σ x y];linear_combination hJ
 exact ⟨e0,e1⟩
private theorem add_poly_add_64 {a b:F[X]} (ha:AddPoly a) (hb:AddPoly b):AddPoly (a+b):=by
 intro R _ _ σ x y
 rw [eval₂_add,eval₂_add,eval₂_add,ha R σ x y,hb R σ x y];ring
private theorem high6_split_64 [IsAlgClosed F] (η : BF64 →+* F) :
 linear η high6-(linear η coc62) ^ 256=
  linear η coV62+C (η coa62)*linear η low6+C (η cob62)*linear η coT62:=by
 obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,
  _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
  _,_,rr,_,eT,eV,_,_,ea,eb,_,_,_,_,ec,_,_,_,_,_⟩:=uASq η
 rw [rr,eV,ea,eb,eT,ec];ring
end Patch23_G387
/-!
## Part 6: Unified `uBPV76_64_35` Transfer Theorem (Patches 2a + 2b + 3 -> closes `G387` completely!)
-/
section Transfer64_35
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary ubl
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation "emb" => (algebraMap BF64 K)
private theorem uA3D_loc (xs:List BF64) :
 (linear emb xs).map jK=linear ((jK).comp emb) xs:=by
 have e:(mapRingHom jK).comp (C.comp emb)=C.comp ((jK).comp emb):=by ext;simp
 unfold linear
 have h:=leval_map (C.comp emb) (mapRingHom jK) xs (Polynomial.X:K[X])
 rw [e] at h
 simpa using h
theorem uBPV76_64_35 {S:Source K} {p:K[X]}
 (f:Frame S 256 8192 (linear emb high6) (linear emb low6) p) :
 ∃ M:ℕ,Witness S M/\
 (256*S.e.natDegree+16640<=S.U.natDegree\/
  (S.U.natDegree=256*S.e.natDegree+16384/\16640<=S.U.natDegree)\/
  32768<=S.U.natDegree\/
  896*M<=1048576+263*S.U.natDegree\/
  (S.U.natDegree=256*S.e.natDegree+2048/\3840*M<=6291456+813*S.U.natDegree)\/
  ((S.U.natDegree=256*S.e.natDegree+4096\/
   256*S.e.natDegree+8192<=S.U.natDegree)/\
   1408*M<=2097152+395*S.U.natDegree)\/
  (S.U.natDegree=256*S.e.natDegree+8192/\
   12288<=S.U.natDegree/\1792*M<=6291456+277*S.U.natDegree)):=by
 let A:Source L:=⟨S.e.map jK,S.J.map jK,S.U.map jK,S.ℓ⟩
 have un:A.U ≠ 0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
 have cop:IsCoprime A.J A.e:=f.red.map (mapRingHom jK)
 have cr:IsCoprime A.U (A.e ^ A.ℓ):=by
  change IsCoprime (S.U.map jK) ((S.e.map jK) ^ S.ℓ)
  rw [<- Polynomial.map_pow]
  exact f.redU.map (mapRingHom jK)
 have raw:Frame A 256 8192 (linear ((jK).comp emb) high6) (linear ((jK).comp emb) low6) (p.map jK):=by
  refine ⟨f.len,f.pow,(Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
   (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en,un,cop,cr,add_linear _ _,add_linear _ _,
   ?_,?_,?_,?_⟩
  ·change S.J.map jK=_;rw [f.ej,Polynomial.map_add,Polynomial.map_mul,uA3D_loc]
  ·change S.U.map jK=_;rw [f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,uA3D_loc]
  ·change (S.J.map jK).natDegree=(S.e.map jK).natDegree+8192;rw [natDegree_map,natDegree_map,f.jd]
  ·change (S.U.map jK).natDegree=max (256*(S.e.map jK).natDegree+256 / 2) (256*(p.map jK).natDegree)
   rw [natDegree_map,natDegree_map,natDegree_map,f.top]
 let R:=A.U.roots.toFinset.filter (fun x => A.J.eval x=0)
 have rt:ujy.Joint A R:=by
  intro x hx
  obtain ⟨u,v⟩:=Finset.mem_filter.mp hx
  have hu:A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
  refine ⟨v,hu,?_⟩
  intro ne
  obtain ⟨b,c,eq⟩:=cop
  have hh:=congrArg (Polynomial.eval x) eq
  simp [eval_add,eval_mul,v,ne] at hh
 have nd:A.U.natDegree=S.U.natDegree:=natDegree_map jK
 have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
 have np:(p.map jK).natDegree=p.natDegree:=natDegree_map jK
 have top:=f.top
 have hd:(linear ((jK).comp emb) high6).natDegree=8192:=udv _ high6 13 unA.1 unA.2
 have copP:IsCoprime (p.map jK) A.e:=by
  obtain ⟨u,v,eq⟩:=cop
  refine ⟨u,v+u*linear ((jK).comp emb) high6,?_⟩
  rw [raw.ej] at eq;linear_combination eq
 have card_le_U:R.card<=A.U.natDegree:=
  ((Finset.card_le_card (Finset.filter_subset _ _)).trans (Multiset.toFinset_card_le _)).trans (Polynomial.card_roots' A.U)
 have small128 : ∀ Q:L[X],Q ≠ 0->Q.natDegree ≤ 128->
  (∀ x:L,(A.e*linear ((jK).comp emb) high6+p.map jK).eval x=0->
   (A.e ^ 256*linear ((jK).comp emb) low6+(p.map jK) ^ 256).eval x=0->Q.eval x=0)->
  R.card<=128:=by
  intro Q qn qd hQ
  have hsub:R ⊆ Q.roots.toFinset:=by
   intro x hx
   have ⟨hJ,hU,_⟩:=rt x hx
   have hJ' : (A.e*linear ((jK).comp emb) high6+p.map jK).eval x=0:=by
    rw [mul_comm,<- raw.ej];exact hJ
   have hU' : (A.e ^ 256*linear ((jK).comp emb) low6+(p.map jK) ^ 256).eval x=0:=by
    have hl:A.ℓ=256:=raw.len
    rw [mul_comm,<- hl,<- raw.eu];exact hU
   exact Multiset.mem_toFinset.mpr ((mem_roots qn).mpr (hQ x hJ' hU'))
  exact ((Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)).trans ((Polynomial.card_roots' Q).trans qd)
 refine ⟨R.card,?_,?_⟩
 ·let Q:=∏ a ∈ R,(Polynomial.X-C a)
  have qn:Q ≠ 0:=Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _
  have qd:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a => a)
  refine ⟨1,by decide,Q,qn,by omega,?_⟩
  intro x hx hu
  have mem:x ∈ R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr hu),hx⟩
  apply (rootMultiplicity_pos qn).mpr
  exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem (fun a => Polynomial.X-C a) mem)
 ·by_cases h65:256*S.e.natDegree+16640<=S.U.natDegree
  ·left;exact h65
  by_cases h32k:32768<=S.U.natDegree
  ·right;right;left;exact h32k
  by_cases d64:(p.map jK).natDegree=A.e.natDegree+64
  ·by_cases he:0 < A.e.natDegree
   ·right;left;exact ⟨by omega,by omega⟩
   ·rcases uGap64_34_z0 (p:=p.map jK) ((jK).comp emb) raw.en (by omega) (by omega) with a | ⟨Q,qn,qd,hQ⟩
    ·have r:=uBCD76_34 raw rt hd a
     right;right;right;right;right;left;exact ⟨.inr (by omega),by omega⟩
    ·have rc:=small128 Q qn qd hQ
     right;right;right;left;omega
  have hlt64:(p.map jK).natDegree < A.e.natDegree+64:=by omega
  by_cases d32:(p.map jK).natDegree=A.e.natDegree+32
  ·by_cases he:0 < A.e.natDegree
   ·rcases uDih76_34_nohi ((jK).comp emb) raw.en copP he d32 with a | ⟨h12,a⟩ | ⟨he32,U',p',α,hU'add,hU'deg,_,hα,hp'deg,hp_eq,hDU_deg⟩
    ·have r:=uBCD76_34 raw rt hd a
     right;right;right;right;right;left;exact ⟨.inr (by omega),by omega⟩
    ·have r:=uBCA75_dyn raw rt hd a
     right;right;right;right;right;right;exact ⟨by omega,by omega,by omega⟩
    ·have he95:A.e.natDegree<=95:=by omega
     let η:=(jK).comp emb
     let h':=linear η high6+U'
     have hh' : AddPoly h':=add_poly_add_64 raw.high hU'add
     have ej' : A.J=A.e*h' + p':=by rw [raw.ej,hp_eq];unfold h';ring
     have dh' : h'.natDegree=8192:=by
      have hdη : (linear η high6).natDegree=8192:=hd
      unfold h';rw [natDegree_add_eq_left_of_natDegree_lt (by omega),hdη]
     have h'n:h' ≠ 0:=by intro z;rw [z,natDegree_zero] at dh';omega
     obtain ⟨p1',ph'⟩:=u4e_shift_64 raw hh' ej' A.e.natDegree (by omega)
     let u' : Axis A 1 0 A.e.natDegree 0 8192:=⟨⟨1,one_ne_zero,natDegree_one,p1'⟩,⟨h',h'n,dh',ph'⟩⟩
     obtain ⟨_,_,pu,pv⟩:=raw.pack le_rfl
     rw [raw.len] at pu pv
     let g':=A.U+C (α ^ 256)*(h' * A.e ^ 256)
     have pg0' : Packed A 1 256 A.e.natDegree (A.e ^ 256):=by
      simpa only [one_mul,mul_zero,add_zero,zero_add] using p1'.mul pv
     have pg1' : Packed A 1 256 A.e.natDegree g':=by
      apply Packed.add
      ·simpa only [one_mul,mul_zero,add_zero,zero_add] using p1'.mul pu
      ·apply Packed.scale
       simpa only [mul_zero,add_zero,zero_add] using ph'.mul pv
     have hg'_eq:g'=A.e ^ 256*((U' + C α * linear η coc62) ^ 256 +
      (linear η low6+C (α ^ 256)*(linear η high6-(linear η coc62) ^ 256+U')))+p' ^ 256:=by
      unfold g' h';rw [raw.eu,raw.len,hp_eq]
      have h1:(A.e*U' + p') ^ 256=A.e ^ 256*U' ^ 256+p' ^ 256:=by
       rw [show (256:ℕ)=2 ^ 8 by decide,add_pow_char_pow _ _ 2,mul_pow]
      have h2:(U' + C α * linear η coc62) ^ 256=U' ^ 256+C (α ^ 256)*(linear η coc62) ^ 256:=by
       rw [show (256:ℕ)=2 ^ 8 by decide,add_pow_char_pow _ _ 2,mul_pow,<- map_pow]
      rw [h1,h2]
      have hsub:linear η high6=(linear η high6-(linear η coc62) ^ 256)+(linear η coc62) ^ 256:=by ring
      rw [hsub];dsimp only [η]
      linear_combination (norm:=(ring_nf;try simp only [show (2:L[X])=0 from CharTwo.two_eq_zero,mul_zero,zero_mul,neg_zero,add_zero,zero_add,sub_zero]))
     have htail_le:(linear η low6+C (α ^ 256)*(linear η high6-(linear η coc62) ^ 256+U')).natDegree<=128:=by
      rw [high6_split_64 η]
      have dl6:(linear η low6).natDegree<=128:=ujC η low6 7 (by decide)
      have dv6:(linear η coV62).natDegree<=32:=ujC η coV62 5 (by decide)
      have dt6:(linear η coT62).natDegree<=64:=ujC η coT62 6 (by decide)
      have d_in:(linear η coV62+C (η coa62)*linear η low6+C (η cob62)*linear η coT62+U').natDegree<=128:=
       (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
        ((natDegree_add_le _ _).trans (max_le (by omega) ((natDegree_C_mul_le _ _).trans dl6)))
        ((natDegree_C_mul_le _ _).trans (by omega)))) (by omega))
      exact (natDegree_add_le _ _).trans (max_le dl6 ((natDegree_C_mul_le _ _).trans d_in))
     have hg'_deg_of (dU:ℕ) (hdU:(U' + C α * linear η coc62).natDegree=dU) (hdU4:4<=dU) :
      g'.natDegree=256*A.e.natDegree+256*dU:=by
      rw [hg'_eq]
      have dDU:((U' + C α * linear η coc62) ^ 256).natDegree=256*dU:=by rw [natDegree_pow,hdU]
      have dsum:((U' + C α * linear η coc62) ^ 256 +
       (linear η low6+C (α ^ 256)*(linear η high6-(linear η coc62) ^ 256+U'))).natDegree=256*dU:=
       (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans dDU
      have hsnz:(U' + C α * linear η coc62) ^ 256 +
       (linear η low6+C (α ^ 256)*(linear η high6-(linear η coc62) ^ 256+U')) ≠ 0:=by
       intro hz;rw [hz,natDegree_zero] at dsum;omega
      have dprod:(A.e ^ 256*((U' + C α * linear η coc62) ^ 256 +
       (linear η low6+C (α ^ 256)*(linear η high6-(linear η coc62) ^ 256+U')))).natDegree=
       256*A.e.natDegree+256*dU:=by
       rw [natDegree_mul (pow_ne_zero 256 raw.en) hsnz,natDegree_pow,dsum]
      have dp256:(p' ^ 256).natDegree<=256*A.e.natDegree:=by rw [natDegree_pow];omega
      rw [natDegree_add_eq_left_of_natDegree_lt (by omega),dprod]
     rcases hDU_deg with h16 | h8 | h4
     ·have hgd:=hg'_deg_of 16 h16 (by decide)
      have hgn:g' ≠ 0:=by intro hz;rw [hz,natDegree_zero] at hgd;omega
      let vg' : Axis A 1 256 A.e.natDegree (256*A.e.natDegree) 4096:=
       ⟨⟨A.e ^ 256,pow_ne_zero _ raw.en,by rw [natDegree_pow],pg0'⟩,⟨g',hgn,by omega,pg1'⟩⟩
      have hcnt:(3*A.e.natDegree+1*A.e.natDegree+4095+1)*7 < (3+1)*(1+1)*(4095+1):=by
       clear * - he95;omega
      have cut:=rect256_g5 u' vg' 3 1 4095 7 ((3*8192+(256*A.e.natDegree+4096)+4095) / 7) 1 1
       rfl (by decide) ⟨0,by decide⟩ (by decide) (by decide) (by rw [raw.len];decide)
       (by clear * -;omega) hcnt
      have rc:=ujy.cut_card cut rt
      right;right;right;right;right;right;exact ⟨by omega,by omega,by clear * - rc nd ne np top d32 he32 he95;omega⟩
     ·have hgd:=hg'_deg_of 8 h8 (by decide)
      have hgn:g' ≠ 0:=by intro hz;rw [hz,natDegree_zero] at hgd;omega
      let vg' : Axis A 1 256 A.e.natDegree (256*A.e.natDegree) 2048:=
       ⟨⟨A.e ^ 256,pow_ne_zero _ raw.en,by rw [natDegree_pow],pg0'⟩,⟨g',hgn,by omega,pg1'⟩⟩
      have hcnt:(4*A.e.natDegree+1*A.e.natDegree+2047+1)*8 < (4+1)*(1+1)*(2047+1):=by
       clear * - he95;omega
      have cut:=rect256_g5 u' vg' 4 1 2047 8 ((4*8192+(256*A.e.natDegree+2048)+2047) / 8) 2 1
       rfl (by decide) ⟨0,by decide⟩ (by decide) (by decide) (by rw [raw.len];decide)
       (by clear * -;omega) hcnt
      have rc:=ujy.cut_card cut rt
      right;right;right;right;right;right;exact ⟨by omega,by omega,by clear * - rc nd ne np top d32 he32 he95;omega⟩
     ·have hgd:=hg'_deg_of 4 h4 (by decide)
      have hgn:g' ≠ 0:=by intro hz;rw [hz,natDegree_zero] at hgd;omega
      let vg' : Axis A 1 256 A.e.natDegree (256*A.e.natDegree) 1024:=
       ⟨⟨A.e ^ 256,pow_ne_zero _ raw.en,by rw [natDegree_pow],pg0'⟩,⟨g',hgn,by omega,pg1'⟩⟩
      have hcnt:(6*A.e.natDegree+2*A.e.natDegree+1023+1)*12 < (6+1)*(2+1)*(1023+1):=by
       clear * - he95;omega
      have cut:=rect256_g5 u' vg' 6 2 1023 12 ((6*8192+2*(256*A.e.natDegree+1024)+1023) / 12) 3 1
       rfl (by decide) ⟨0,by decide⟩ (by decide) (by decide) (by rw [raw.len];decide)
       (by clear * -;omega) hcnt
      have rc:=ujy.cut_card cut rt
      right;right;right;right;right;right;exact ⟨by omega,by omega,by clear * - rc nd ne np top d32 he32 he95;omega⟩
   ·rcases umz.uDih76_34_z0 (p:=p.map jK) ((jK).comp emb) raw.en (by omega) (by omega) with a | ⟨Q,qn,qd,hQ⟩
    ·have r:=uBCD76_34 raw rt hd a
     right;right;right;right;right;left;exact ⟨.inr (by omega),by omega⟩
    ·have rc:=small128 Q qn (by omega) hQ
     right;right;right;left;omega
  by_cases dgt32:A.e.natDegree+32 < (p.map jK).natDegree
  ·have r:=uBCD76_34 raw rt hd (umz.uAz7_76_34 ((jK).comp emb) raw.en hlt64 (by omega) (by omega) d32)
   right;right;right;right;right;left;exact ⟨.inr (by omega),by omega⟩
  have hlt32:(p.map jK).natDegree < A.e.natDegree+32:=by omega
  by_cases d16:(p.map jK).natDegree=A.e.natDegree+16
  ·by_cases he:0 < A.e.natDegree
   ·rcases uDPm76_34_g5 ((jK).comp emb) raw.en copP he d16 with a | ⟨h47,a⟩ | ⟨h32,h46,U',p',hU'add,hU'deg,hp'deg,hp_eq⟩
    ·have r:=uBCD76_34 raw rt hd a
     right;right;right;right;right;left;exact ⟨.inl (by omega),by omega⟩
    ·have r:=uBCA75_dyn raw rt hd a
     right;right;right;right;right;left;exact ⟨.inl (by omega),by omega⟩
    ·let h':=linear ((jK).comp emb) high6+U'
     have hh' : AddPoly h':=add_poly_add_64 raw.high hU'add
     have ej' : A.J=A.e*h' + p':=by rw [raw.ej,hp_eq];unfold h';ring
     have dh' : h'.natDegree=8192:=by
      unfold h';rw [natDegree_add_eq_left_of_natDegree_lt (by omega),hd]
     have h'n:h' ≠ 0:=by intro z;rw [z,natDegree_zero] at dh';omega
     obtain ⟨p1',ph'⟩:=u4e_shift_64 raw hh' ej' A.e.natDegree (by omega)
     let u' : Axis A 1 0 A.e.natDegree 0 8192:=⟨⟨1,one_ne_zero,natDegree_one,p1'⟩,⟨h',h'n,dh',ph'⟩⟩
     obtain ⟨_,_,pu,pv⟩:=raw.pack le_rfl
     rw [raw.len] at pu pv
     let v:Axis A 0 256 0 (256*A.e.natDegree) 4096:=
      ⟨⟨A.e ^ 256,pow_ne_zero _ raw.en,by rw [natDegree_pow],pv⟩,
       ⟨A.U,raw.un,by omega,pu⟩⟩
     by_cases h36:A.e.natDegree<=36
     ·have hcnt:(7*A.e.natDegree+1*0+4095+1)*15 < (7+1)*(1+1)*(4095+1):=by
       clear * - h36;omega
      have cut:=rect256_g5 u' v 7 1 4095 15 ((7*8192+A.U.natDegree+4095) / 15) 1 1
       rfl (by decide) ⟨0,by decide⟩ (by decide) (by decide) (by rw [raw.len];decide)
       (by clear * - nd ne np top d16;omega) hcnt
      have rc:=ujy.cut_card cut rt
      right;right;right;right;right;left;exact ⟨.inl (by omega),by clear * - rc nd ne np top d16 h32 h36;omega⟩
     ·have hcnt:(6*A.e.natDegree+1*0+4095+1)*13 < (6+1)*(1+1)*(4095+1):=by
       clear * - h46;omega
      have cut:=rect256_g5 u' v 6 1 4095 13 ((6*8192+A.U.natDegree+4095) / 13) 1 1
       rfl (by decide) ⟨0,by decide⟩ (by decide) (by decide) (by rw [raw.len];decide)
       (by clear * - nd ne np top d16;omega) hcnt
      have rc:=ujy.cut_card cut rt
      right;right;right;right;right;left;exact ⟨.inl (by omega),by clear * - rc nd ne np top d16 h36 h46;omega⟩
   ·rcases umz.uDPm76_34_z0 (p:=p.map jK) ((jK).comp emb) raw.en (by omega) (by omega) with a | ⟨Q,qn,qd,hQ⟩
    ·have r:=uBCD76_34 raw rt hd a
     right;right;right;right;right;left;exact ⟨.inl (by omega),by omega⟩
    ·have rc:=small128 Q qn (by omega) hQ
     right;right;right;left;omega
  by_cases d8:(p.map jK).natDegree=A.e.natDegree+8
  ·have hWle:(A.e ^ 2*linear ((jK).comp emb) coW62+(p.map jK) ^ 2 -
    C (((jK).comp emb) coh62)*(p.map jK)*A.e).natDegree<=2*A.e.natDegree+16:=by
    have dw0:(linear ((jK).comp emb) coW62).natDegree<=16:=ujC _ coW62 4 (by decide)
    apply (natDegree_sub_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le
     (natDegree_mul_le.trans (by rw [natDegree_pow];omega)) (by rw [natDegree_pow];omega))) ?_
    exact natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega))
   by_cases hdw:(A.e ^ 2*linear ((jK).comp emb) coW62+(p.map jK) ^ 2 -
    C (((jK).comp emb) coh62)*(p.map jK)*A.e).natDegree=2*A.e.natDegree+16
   ·have ind44:=G5Gap8Grid44.uAz7_76_44_of_dw ((jK).comp emb) raw.en (by omega) hdw
    have r:=G5Gap8Grid44.uBCD76_44 raw rt hd ind44
    right;right;right;right;left;exact ⟨by omega,by omega⟩
   ·have ind35:=uAuI76_35_gap8_lt ((jK).comp emb) raw.en d8 (by omega)
    have r:=uBCD76_35 raw rt hd ind35
    right;right;right;left;omega
  by_cases d4:(p.map jK).natDegree=A.e.natDegree+4
  ·by_cases he:0 < A.e.natDegree
   ·have r:=uBCD76_35 raw rt hd (uAuI76_35_gap4 ((jK).comp emb) raw.en he d4)
    right;right;right;left;omega
   ·right;right;right;left;omega
  have r:=uBCD76_35 raw rt hd (uAz7_76_35 ((jK).comp emb) raw.en hlt32 d4 d8 d16)
  right;right;right;left;omega
end Transfer64_35
end ProximityPrize.SubmissionBinaryLower.ucG.uvA
