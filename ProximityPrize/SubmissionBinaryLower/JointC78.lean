import ProximityPrize.SubmissionBinaryLower.TransferF73
set_option Elab.async false
section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw uoI ujy
open scoped BigOperators Classical
variable {F : Type} [Field F] [CharP F 2]
def IndC78 (e r L:F[X]) : Prop :=
  ∀ a b c d f g h i j k m n o:F[X],
    a^256*e^2+b^256*r*e+c^256*r^2+
    d^256*L*e^2+f^256*L*r*e+g^256*L*r^2+
    h^256*L^2*e^2+i^256*L^2*r*e+j^256*L^2*r^2+
    k^256*L^3*e^2+m^256*L^3*r*e+n^256*L^3*r^2+o^256*L^4*e^2=0 ->
    a=0 /\ b=0 /\ c=0 /\ d=0 /\ f=0 /\ g=0 /\ h=0 /\ i=0 /\ j=0 /\ k=0 /\ m=0 /\ n=0 /\ o=0
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 5400
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75.gC
open Polynomial ucw uoI ujy
open scoped BigOperators Classical
noncomputable section
variable {F : Type} [Field F] [CharP F 2]
local notation (priority := high) "X" => Polynomial.X
private theorem uq5 [PerfectRing F 2] (i : ℕ) (p : F[X]) :
    ∃ q : F[X], residue 256 i p = Polynomial.X ^ i * q ^ 256 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ea⟩ := hp
    obtain ⟨b, eb⟩ := hq
    exact ⟨a + b, by rw [residue_add, ea, eb, show (256 : ℕ) = 2 ^ 8 by decide, add_pow_char_pow _ _ 2, mul_add]⟩
  | monomial n c =>
    by_cases eq : n % 256 = i
    . have h : residue 256 i (monomial n c) = monomial n c := by
        ext j
        by_cases k : n = j
        . subst j; simp [coeff_residue, eq]
        . simp [coeff_residue, coeff_monomial, k]
      let z := ((frobeniusEquiv F 2).symm^[8]) c
      have d : z ^ 256 = c := iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 8
      refine ⟨C z * Polynomial.X ^ (n / 256), ?_⟩
      rw [h, <- C_mul_X_pow_eq_monomial, mul_pow, <- map_pow, d, <- pow_mul, mul_left_comm, <- pow_add,
        show i + n / 256 * 256 = n by omega]
    . refine ⟨0, ?_⟩
      rw [zero_pow (by decide : (256 : ℕ) ≠ 0), mul_zero]
      ext j
      by_cases k : n = j
      . subst j; simp [coeff_residue, eq]
      . simp [coeff_residue, coeff_monomial, k]
private def project (i : ℕ) (p : F[X][X]) : F[X][X] :=
 AddMonoidAlgebra.ofCoeff (p.coeff.filter (fun n => n % 256 = i))
private theorem uAWW (i : ℕ) (p : F[X][X]) (n : ℕ) :
 (project i p).coeff n = if n % 256 = i then p.coeff n else 0 := by
 rw [project,AddMonoidAlgebra.coeff_ofCoeff,Finsupp.filter_apply]
private theorem uAkl (i : ℕ) (p q : F[X][X]) :
 project i (p+q) = project i p + project i q := by
 ext n
 simp only [uAWW,coeff_add]
 split_ifs <;> simp
private theorem uBCQ (i : ℕ) (a : F[X]) (p : F[X][X]) :
 project i (C a*p) = C a*project i p := by
 ext n
 simp only [uAWW,coeff_C_mul]
 split_ifs <;> simp
private theorem uDAP (i : ℕ) (p : F[X][X]) :
 project i (X^256*p) = X^256*project i p := by
 ext n
 simp only [uAWW,coeff_X_pow_mul']
 split_ifs <;> simp <;> omega
private theorem uBCS (i : ℕ) {p : F[X][X]} (dv : (X+C X)^256 ∣ p) :
 (project i p).eval X = 0 := by
 obtain ⟨v,rfl⟩ := dv
 rw [show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2,show (2:ℕ)^8=256 by decide,
  add_mul, <- map_pow,uAkl,uDAP,uBCQ]
 simp [CharTwo.add_self_eq_zero]
private theorem uBCR (i : ℕ) (p a : F[X]) :
 (project i (C a * here p)).eval X = a * residue 256 i p := by
 have eq : project i (here p) = here (residue 256 i p) := by
  ext n
  simp only [uAWW,here, coeff_map,coeff_residue]
  split_ifs <;>simp
 rw [uBCQ,eq,eval_mul,eval_C,here,eval_map,eval₂_C_X]
private theorem swapHere (p : F[X]) : Bivariate.swap (here p) = C p := by
 induction p using Polynomial.induction_on' with
 | add p q hp hq => simp only [here,Polynomial.map_add,map_add] at *;rw [hp,hq]
 | monomial j x =>
   rw [<- C_mul_X_pow_eq_monomial]
   simp only [here,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
     map_mul,map_pow,Bivariate.swap_C_C,Bivariate.swap_Y]
private theorem swapStep (p : F[X]) : Bivariate.swap (step p) = step p := by
 induction p using Polynomial.induction_on' with
 | add p q hp hq => simp only [step,here,Polynomial.map_add,add_comp,map_add] at *;rw [hp,hq]
 | monomial j x =>
   rw [<- C_mul_X_pow_eq_monomial]
   simp only [step,here,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
     mul_comp,C_comp,pow_comp,X_comp,map_mul,map_pow,map_add,Bivariate.swap_C_C,Bivariate.swap_Y,
     Bivariate.swap_C, add_comm]
private theorem swapCoeff (p : F[X][X]) (i j : ℕ) :
 ((Bivariate.swap p).coeff i).coeff j = (p.coeff j).coeff i := by
 induction p using Polynomial.induction_on' with
 | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
 | monomial n p =>
   induction p using Polynomial.induction_on' with
   | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
   | monomial m c =>
     rw [Bivariate.swap_monomial_monomial]
     by_cases hi : m = i <;> by_cases hj : n = j <;> simp [coeff_monomial,Finsupp.single_apply, *]
private theorem allShift {R : Finset F} (P : F[X][X])
 (small : (Bivariate.swap P).natDegree < R.card)
 (zero : ∀ x ∈ R, X^256 ∣ P.map (evalRingHom x)) :
 (X+C X)^256 ∣ taylorAlgHom X P := by
 have u : X^256 ∣ P := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  apply vanish_on _ R
  . apply lt_of_le_of_lt _ small
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [<- swapCoeff, coeff_eq_zero_of_natDegree_lt hi, coeff_zero]
  . intro x hx
    have h := X_pow_dvd_iff.mp (zero x hx) j hj
    simpa using h
 simpa using _root_.map_dvd (taylorAlgHom X) u
variable {S : Source F} {p h l : F[X]}
private def loc (w : Fin 3 -> Fin 5 -> F[X]) (e p h l : F[X]) : F[X][X] :=
 ∑ i, ∑ j, step (w i j) * (C e*here h + C p)^i.val * C e^(2-i.val) * here l^j.val
private theorem loc_deg {w : Fin 3 -> Fin 5 -> F[X]} {e : F[X]} {k d : ℕ}
 (dw : ∀ i j,(w i j).natDegree <= k) (de : e.natDegree <= d) (dp : p.natDegree <= d) :
 (Bivariate.swap (loc w e p h l)).natDegree <= k+2*d := by
 simp only [loc,map_sum,map_mul,map_add,map_pow,swapStep,swapHere,Bivariate.swap_C]
 apply natDegree_sum_le_of_forall_le
 intro i _
 apply natDegree_sum_le_of_forall_le
 intro j _
 have m : (here e * C h + here p).natDegree <= d :=
  (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans
   (by rw [natDegree_C,add_zero]; exact (here_deg e).trans de)) ((here_deg p).trans dp))
 apply natDegree_mul_le.trans
 rw [natDegree_pow,natDegree_C,mul_zero,add_zero]
 apply natDegree_mul_le.trans
 rw [natDegree_pow]
 apply (Nat.add_le_add natDegree_mul_le (Nat.mul_le_mul_left _ ((here_deg e).trans de))).trans
 rw [natDegree_pow]
 apply (Nat.add_le_add_right (Nat.add_le_add ((step_deg _).trans (dw i j)) (Nat.mul_le_mul_left _ m)) _).trans
 rw [add_assoc,<-add_mul,show i.val+(2-i.val)=2 by omega]
private theorem evalLoc {A : Type} [CommRing A] (σ : F →+* A) (x y : A)
 (w : Fin 3 -> Fin 5 -> F[X]) (e p h l : F[X]) :
 see σ y x (loc w e p h l) =
 ∑ i,∑ j,(w i j).eval₂ σ (x+y)*(e.eval₂ σ x*h.eval₂ σ y + p.eval₂ σ x)^i.val *
  (e.eval₂ σ x)^(2-i.val) * (l.eval₂ σ y)^j.val := by
 simp only [loc,map_sum,map_mul,map_add,map_pow,see_here,see_step,see_eval,add_comm]
private theorem loc_zero {w : Fin 3 -> Fin 5 -> F[X]} {H P:F[X]} (f : Frame S 256 8192 H l P) (ej:S.J=h*S.e+p) (ha:AddPoly h)
 (rel : (∑ i,∑ j,w i j * h^i.val * S.U^j.val * (S.e^256)^(4-j.val)) = 0)
 (x : F) (hx : S.J.eval x=0 /\ S.U.eval x=0 /\ S.e.eval x ≠0) :
 X^256 ∣ (loc w S.e p h l).map (evalRingHom x) := by
 let I:=Ideal.span ({(X:F[X])^256}:Set F[X])
 let A:=F[X] ⧸ I
 let q : F[X] →+* A:=Ideal.Quotient.mk I
 rw [<- Ideal.mem_span_singleton,<-Ideal.Quotient.eq_zero_iff_mem]
 change q _ = 0
 rcases subsingleton_or_nontrivial A with hs|ht
 .exact Subsingleton.elim _ _
 letI : Nontrivial A:=ht
 let σ : F →+* A:=q.comp C
 let y := q X
 let a := σ x
 haveI : CharP A 2:=charP_of_injective_ringHom σ.injective 2
 have nil : y^(2^8)=0 := by
  unfold y
  rw [<-map_pow]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have ev (t : F[X]) : t.eval₂ σ a = σ (t.eval x) := eval₂_at_apply _ _
 have hu : IsUnit (S.e.eval₂ σ a) := by rw [ev];exact (isUnit_iff_ne_zero.mpr hx.2.2).map σ
 have hj : S.e.eval₂ σ a*h.eval₂ σ a = p.eval₂ σ a := by
  have z : S.J.eval₂ σ a = 0 := by rw [ev,hx.1,map_zero]
  rw [ej,eval₂_add,eval₂_mul,mul_comm] at z
  simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
 have hh : S.e.eval₂ σ a*h.eval₂ σ y+p.eval₂ σ a = S.e.eval₂ σ a*h.eval₂ σ (a+y) := by
  rw [ha A σ a y,<-hj,mul_add,add_comm]
 have u : S.U.eval₂ σ (a+y) = l.eval₂ σ y * (S.e.eval₂ σ a)^256 := by
  have z : S.U.eval₂ σ a = 0 := by rw [ev,hx.2.1,map_zero]
  rw [f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow] at z
  rw [f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,f.low A σ a y,
    show (256:ℕ)=2^8 by decide,step_pow σ a y 8 nil, step_pow σ a y 8 nil]
  linear_combination z
 have evQ : (q.comp (mapRingHom (evalRingHom x))) =
  (see σ y a) := by
  ext <;> simp [see,σ,a,y]
 change (q.comp (mapRingHom (evalRingHom x))) (loc w S.e p h l) = 0
 rw [evQ]
 rw [evalLoc,hh]
 apply (hu.pow 1024).mul_right_inj.mp
 rw [mul_zero]
 have vv := congrArg (eval₂RingHom σ (a+y)) rel
 simp only [map_zero,map_sum,map_mul,map_pow,coe_eval₂RingHom,u,
   show (256:ℕ)=2^8 by decide,step_pow σ a y 8 nil] at vv
 rw [<- mul_zero ((S.e.eval₂ σ a)^2),<-vv]
 simp only [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 rw [mul_pow,mul_pow]
 have ri := show i.val+(2-i.val)=2 by omega
 have rj := show j.val+(4-j.val)=4 by omega
 generalize (S.e.eval₂ σ a) = v
 have i2 : v^i.val * v^(2-i.val)=v^2 := by rw [<-pow_add,ri]
 have j2 : (v^(2^8))^j.val * (v^(2^8))^(4-j.val)=v^1024 := by rw [<-pow_add,rj,<-pow_mul];rfl
 linear_combination (w i j).eval₂ σ (a+y)*(h.eval₂ σ (a+y))^i.val*(l.eval₂ σ y)^j.val *
   (v^1024*i2-v^2*j2)
private theorem undo (p : F[X]) :
 taylorAlgHom X (step p) = here p := by
 change taylor X (taylor X (here p)) = _
 rw [taylor_taylor,CharTwo.add_self_eq_zero,taylor_zero]
private theorem spread (p : F[X]) (add : AddPoly p) :
 taylorAlgHom X (here p) = C p + here p := by
 have a := add (F[X][X]) (C.comp C) (C X) X
 have b : eval₂RingHom ((C : F[X] →+* F[X][X]).comp C) (C X) =
   C.comp (RingHom.id F[X]) := by ext <;> simp
 have c : eval₂RingHom ((C : F[X] →+* F[X][X]).comp C) X = mapRingHom C := by ext <;> simp
 have d : eval₂RingHom ((C : F[X] →+* F[X][X]).comp C) (C X+X) =
   (taylorAlgHom X).toRingHom.comp (mapRingHom C) := by
  have et (v : F[X][X]) : (taylorAlgHom X) v = taylor X v := rfl
  ext <;> simp [et,taylor_apply,add_comm]
 exact (DFunLike.congr_fun d p).symm.trans (a.trans
  (congrArg₂ (· + ·) (DFunLike.congr_fun b p) (DFunLike.congr_fun c p)))
private def expand (e r L a b c d f g h i j k m n o : F[X]) : F[X][X] :=
 C (e^2)*here a + C (r*e)*here b + C (r^2)*here c +
 C (L*e^2)*here d + C (L*r*e)*here f + C (L*r^2)*here g +
 C (L^2*e^2)*here h + C (L^2*r*e)*here i + C (L^2*r^2)*here j +
 C (L^3*e^2)*here k + C (L^3*r*e)*here m + C (L^3*r^2)*here n + C (L^4*e^2)*here o
private theorem kill [PerfectRing F 2] {e r L : F[X]} (ind : IndC78 e r L)
 (a b c d f g h i j k m n o : F[X])
 (van : (X+C X)^256 ∣ expand e r L a b c d f g h i j k m n o) :
 a=0 /\ b=0 /\ c=0 /\ d=0 /\ f=0 /\ g=0 /\ h=0 /\ i=0 /\ j=0 /\ k=0 /\ m=0 /\ n=0 /\ o=0 := by
 have pass (t : ℕ) :
   residue 256 t a = 0 /\ residue 256 t b = 0 /\ residue 256 t c = 0 /\
   residue 256 t d = 0 /\ residue 256 t f = 0 /\ residue 256 t g = 0 /\
   residue 256 t h = 0 /\ residue 256 t i = 0 /\ residue 256 t j = 0 /\
   residue 256 t k = 0 /\ residue 256 t m = 0 /\ residue 256 t n = 0 /\ residue 256 t o = 0 := by
  have z := uBCS t van
  simp only [expand,uAkl,eval_add,uBCR] at z
  obtain ⟨a',ha⟩ := uq5 t a
  obtain ⟨b',hb⟩ := uq5 t b
  obtain ⟨c',hc⟩ := uq5 t c
  obtain ⟨d',hd⟩ := uq5 t d
  obtain ⟨f',hf⟩ := uq5 t f
  obtain ⟨g',hg⟩ := uq5 t g
  obtain ⟨h',hh⟩ := uq5 t h
  obtain ⟨i',hi⟩ := uq5 t i
  obtain ⟨j',hj⟩ := uq5 t j
  obtain ⟨k',hk⟩ := uq5 t k
  obtain ⟨m',hm⟩ := uq5 t m
  obtain ⟨n',hn⟩ := uq5 t n
  obtain ⟨o',ho⟩ := uq5 t o
  rw [ha,hb,hc,hd,hf,hg,hh,hi,hj,hk,hm,hn,ho] at z ⊢
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := ind a' b' c' d' f' g' h' i' j' k' m' n' o' (by
   apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R:=F)))
   linear_combination z)
  simp
 have eq (v : F[X]) (z : ∀ t,residue 256 t v=0) : v=0 := by
  ext n
  simpa using congrArg (fun p : F[X] => p.coeff n) (z (n%256))
 exact ⟨eq a (fun t=>(pass t).1),
   eq b (fun t=>(pass t).2.1),
   eq c (fun t=>(pass t).2.2.1),
   eq d (fun t=>(pass t).2.2.2.1),
   eq f (fun t=>(pass t).2.2.2.2.1),
   eq g (fun t=>(pass t).2.2.2.2.2.1),
   eq h (fun t=>(pass t).2.2.2.2.2.2.1),
   eq i (fun t=>(pass t).2.2.2.2.2.2.2.1),
   eq j (fun t=>(pass t).2.2.2.2.2.2.2.2.1),
   eq k (fun t=>(pass t).2.2.2.2.2.2.2.2.2.1),
   eq m (fun t=>(pass t).2.2.2.2.2.2.2.2.2.2.1),
   eq n (fun t=>(pass t).2.2.2.2.2.2.2.2.2.2.2.1),
   eq o (fun t=>(pass t).2.2.2.2.2.2.2.2.2.2.2.2)⟩
private theorem ident {e : F[X]} (w : Fin 3 -> Fin 5 -> F[X]) (w1:w 1 4=0) (w2:w 2 4=0) (hh : AddPoly h) (ll : AddPoly l) :
 taylorAlgHom X (loc w e p h l) =
 expand e (e*h+p) l
  (w 0 0+w 0 4*l^4+w 0 1*l+w 0 2*l^2+w 0 3*l^3+w 1 0*h+w 1 1*h*l+w 1 2*h*l^2+w 1 3*h*l^3+w 2 0*h^2+w 2 1*h^2*l+w 2 2*h^2*l^2+w 2 3*h^2*l^3) (w 1 0+w 1 1*l+w 1 2*l^2+w 1 3*l^3) (w 2 0+w 2 1*l+w 2 2*l^2+w 2 3*l^3)
  (w 0 1+w 0 3*l^2+w 1 1*h+w 1 3*h*l^2+w 2 1*h^2+w 2 3*h^2*l^2) (w 1 1+w 1 3*l^2) (w 2 1+w 2 3*l^2)
  (w 0 2+w 0 3*l+w 1 2*h+w 1 3*h*l+w 2 2*h^2+w 2 3*h^2*l) (w 1 2+w 1 3*l) (w 2 2+w 2 3*l)
  (w 0 3+w 1 3*h+w 2 3*h^2) (w 1 3) (w 2 3) (w 0 4) := by
 have ct (v : F[X]) : taylorAlgHom X (C v) = C v := taylor_C _ _
 simp only [loc,map_sum,map_mul,map_add,map_pow,ct,undo,spread _ hh,spread _ ll,
   Fin.sum_univ_three,Fin.sum_univ_five,w1,w2,zero_mul,add_zero,show (4:Fin 5).val=4 by rfl,show (3:Fin 5).val=3 by rfl,Fin.val_zero,Fin.val_one,Fin.val_two, Nat.sub_zero,
   show (2:ℕ)-1=1 by decide,Nat.sub_self,pow_zero,pow_one,mul_one]
 simp only [expand,here,Polynomial.map_zero,zero_mul,add_zero,map_add,map_mul,map_pow,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
   show ∀ a b:F[X][X],(a+b)^3=(a^2+b^2)*(a+b) from fun a b => by rw [pow_succ,add_pow_char _ _ 2],
   show ∀ a b:F[X][X],(a+b)^4=a^4+b^4 from fun a b => add_pow_char_pow a b 2 2,add_pow_char _ _ 2]
 ring_nf
 simp only [CharTwo.two_eq_zero,mul_zero,add_zero,zero_add]
private theorem clearGrid [PerfectRing F 2] {c:ℕ} {R : Finset F} {H P:F[X]} (f : Frame S 256 8192 H l P) (ej:S.J=h*S.e+p) (ha:AddPoly h)
 (rt : Joint S R) (big : 24*c+2*c < R.card) (de : S.e.natDegree <= c) (dp : p.natDegree <= c)
 (ind : IndC78 S.e (S.e*h+p) l)
 (w : Fin 3 -> Fin 5 -> F[X]) (dw : ∀ i j,(w i j).natDegree<=24*c)
 (w1:w 1 4=0) (w2:w 2 4=0) (van : (∑ i,∑ j,w i j * h^i.val * S.U^j.val * (S.e^256)^(4-j.val)) = 0) :
 ∀ i j,w i j = 0 := by
 have dv := allShift (loc w S.e p h l) ((loc_deg dw de dp).trans_lt big)
  (fun x hx => loc_zero f ej ha van x (rt _ hx))
 rw [ident w w1 w2 ha f.low] at dv
 obtain ⟨a,b,c,d,u,v,g,i,j,q,y,z,o⟩ := kill ind _ _ _ _ _ _ _ _ _ _ _ _ _ dv
 simp only [y,z,zero_mul,add_zero] at u v i j q
 simp only [u,v,i,j,y,z,q,zero_mul,add_zero] at b c d g
 simp only [u,v,i,j,y,z,q,b,c,d,g,o,zero_mul,add_zero] at a
 intro s t
 fin_cases s <;> fin_cases t <;> first | exact a | exact b | exact c | exact d | exact u | exact v | exact g | exact i | exact j | exact q | exact y | exact z | exact o | exact w1 | exact w2
theorem gridC78 [PerfectRing F 2] {R : Finset F} (f : Frame S 256 8192 h l p)
 (gap:S.U.natDegree=256*S.e.natDegree+8192) (rt : Joint S R) (dh : h.natDegree = 8192)
 (ind : IndC78 S.e (S.e*h+p) l) :
 12 * R.card <= 8192 + 4 * S.U.natDegree + 24*(S.U.natDegree/256) := by
 let c:=S.U.natDegree/256
 have size75:256*c<=S.U.natDegree:=by unfold c;omega
 by_cases small : R.card <= 26*c
 . omega
 have top := f.top
 have def75:c=S.U.natDegree/256:=rfl
 have de : S.e.natDegree <= c := by omega
 have dp : p.natDegree <= c := by omega
 have ax := f.u4e dh (by decide) c (by omega)
 obtain ⟨_,_,pu,pv⟩ := f.pack le_rfl

 let i (z:Fin 13):Fin 3:=⟨z.val%3,by omega⟩
 let j (z:Fin 13):Fin 5:=⟨z.val/3,by omega⟩
 let B (z:Fin 13 × Fin (24*c+1)):F[X]:=
   h ^ (i z.1).val * S.U ^ (j z.1).val * (S.e^256)^(4-(j z.1).val) * X^z.2.val
 have pk (z) : Packed S 2 (4*S.ℓ) (2*c+(24*c)) (B z) := by
  have p1 : Packed S 2 0 (2*c) (h^(i z.1).val) := by
   have q := (ax.1.pow (2-(i z.1).val)).mul (ax.2.pow (i z.1).val)
   have hz : (i z.1).val <= 2 := by omega
   rw [one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    <- add_mul,Nat.sub_add_cancel hz] at q
   exact q
  have p2 : Packed S 0 (4*S.ℓ) 0 (S.U ^ (j z.1).val * (S.e^256)^(4-(j z.1).val)) := by
   have q := (pu.pow (j z.1).val).mul (pv.pow (4-(j z.1).val))
   rw [mul_zero,mul_zero,zero_add,<-add_mul,show (j z.1).val+(4-(j z.1).val)=4 by omega,
     f.len] at q
   rw [f.len]
   exact q
  simpa only [B,add_zero,zero_add,<-mul_assoc] using ((p1.mul p2).shift z.2.val).raise
    (c' := 2*c+(24*c)) (by omega)

 have deg (z) : (B z).natDegree <= 8192+4*S.U.natDegree+(24*c) := by
  have topij:(i z.1).val+(j z.1).val<=5:=by unfold i j;dsimp;omega
  have b:=(j z.1).isLt
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_mul_le (natDegree_X_pow _).le).trans
  apply (Nat.add_le_add (Nat.add_le_add natDegree_mul_le le_rfl) le_rfl).trans
  rw [natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,dh,gap,mul_add,<-add_assoc]
  have rr:=show (j z.1).val*(256*S.e.natDegree)+(4-(j z.1).val)*(256*S.e.natDegree)=4*(256*S.e.natDegree) by rw[<-add_mul,Nat.add_sub_of_le (by omega)]
  omega
 have good (w : Fin 13 × Fin (24*c+1) -> F) (nz : w≠0) :
  (∑ z,C (w z)*B z)≠0 := by
  intro hz
  let v (a:Fin 13):F[X] := row (fun t : Fin (24*c+1) => w (a,t))
  let r (s:Fin 3) (t:Fin 5):F[X]:=if h:s.val+3*t.val<13 then v ⟨_,h⟩ else 0
  have vv : (∑ a:Fin 13, v a * h^(i a).val * S.U^(j a).val * (S.e^256)^(4-(j a).val)) = 0 := by
   rw [<-hz, Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro a _
   unfold v row
   rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro t _
   unfold B
   ring
  have van : (∑ a,∑ b,r a b * h^a.val * S.U^b.val * (S.e^256)^(4-b.val)) = 0 := by
   rw [<-vv,Fin.sum_univ_three]
   simp only [Fin.sum_univ_five,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
   change ((v 0 * h^0 * S.U^0 * (S.e^256)^4)+((v 3 * h^0 * S.U^1 * (S.e^256)^3)+((v 6 * h^0 * S.U^2 * (S.e^256)^2)+((v 9 * h^0 * S.U^3 * (S.e^256)^1)+(v 12 * h^0 * S.U^4 * (S.e^256)^0)))))+((v 1 * h^1 * S.U^0 * (S.e^256)^4)+((v 4 * h^1 * S.U^1 * (S.e^256)^3)+((v 7 * h^1 * S.U^2 * (S.e^256)^2)+((v 10 * h^1 * S.U^3 * (S.e^256)^1)+((0:F[X])*h^1*S.U^4*(S.e^256)^0)))))+((v 2 * h^2 * S.U^0 * (S.e^256)^4)+((v 5 * h^2 * S.U^1 * (S.e^256)^3)+((v 8 * h^2 * S.U^2 * (S.e^256)^2)+((v 11 * h^2 * S.U^3 * (S.e^256)^1)+((0:F[X])*h^2*S.U^4*(S.e^256)^0))))) = ((v 0 * h^0 * S.U^0 * (S.e^256)^4)+((v 1 * h^1 * S.U^0 * (S.e^256)^4)+((v 2 * h^2 * S.U^0 * (S.e^256)^4)+((v 3 * h^0 * S.U^1 * (S.e^256)^3)+((v 4 * h^1 * S.U^1 * (S.e^256)^3)+((v 5 * h^2 * S.U^1 * (S.e^256)^3)+((v 6 * h^0 * S.U^2 * (S.e^256)^2)+((v 7 * h^1 * S.U^2 * (S.e^256)^2)+((v 8 * h^2 * S.U^2 * (S.e^256)^2)+((v 9 * h^0 * S.U^3 * (S.e^256)^1)+((v 10 * h^1 * S.U^3 * (S.e^256)^1)+((v 11 * h^2 * S.U^3 * (S.e^256)^1)+(v 12 * h^0 * S.U^4 * (S.e^256)^0)))))))))))))
   ring
  have dr (s t):(r s t).natDegree<=24*c:=by
    unfold r
    split
    · exact row_deg _
    simp
  have zr := clearGrid (c:=c) f f.ej f.high rt (by omega) de dp ind r dr rfl rfl van
  apply nz
  funext ⟨a,t⟩
  have va:v a=0:=by
    have z:=zr (i a) (j a)
    unfold r i j at z
    dsimp only at z
    rw[dif_pos (by omega)] at z
    convert z using 2
    apply Fin.ext
    dsimp
    omega
  exact row_zero (fun t : Fin (24*c+1) => w (a,t)) va t
 have cnt : (2*c+(24*c)+1)*12 < Fintype.card (Fin 13 × Fin (24*c+1)) := by
   simp only [Fintype.card_prod,Fintype.card_fin]
   omega
 obtain ⟨Q,qn,qd,cut⟩ := interpolateWith S B 2 (4*S.ℓ) (2*c+(24*c)) 12 _ pk deg good
    (by rw [f.len]; decide) cnt
 have bound : Cut S ((8192+4*S.U.natDegree+(24*c))/12) := ⟨12,by decide,Q,qn,by omega,cut⟩
 have cc := cut_card bound rt
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucG.rect75.gC
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw uoI ujy
open scoped BigOperators Classical
variable {F : Type} [Field F] [CharP F 2]
private theorem drop62 (A B : F[X]) (hb:0<B.natDegree) :
    ∃ K:F[X], K.natDegree=0 /\ (A-K*B).natDegree<=A.natDegree /\ (A-K*B).natDegree≠B.natDegree /\
       ((A-K*B)=A \/ (A-K*B).natDegree<B.natDegree) := by
  by_cases eq:A.natDegree=B.natDegree
  . let K:=C (A.leadingCoeff/B.leadingCoeff)
    have b:B≠0:=by intro e;rw[e,natDegree_zero] at hb;omega
    have r:(A-K*B).coeff B.natDegree=0:=by
      unfold K
      rw[coeff_sub,coeff_C_mul,<-eq,coeff_natDegree,eq,coeff_natDegree,
        div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr b),sub_self]
    have l:(A-K*B).natDegree<=A.natDegree:=
      (natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_C_mul_le ..).trans eq.ge))
    have n:(A-K*B).natDegree≠B.natDegree:=by
      intro h
      rw[<-h,coeff_natDegree,leadingCoeff_eq_zero] at r
      rw [r,natDegree_zero] at h
      omega
    exact ⟨K,natDegree_C _,l,n,.inr (by omega)⟩
  exact ⟨0,by simp,by simp,by simpa using eq,Or.inl (by simp)⟩
private theorem uDcv (η:BF64 →+* F) (A:F[X]) (ha:A.natDegree=0) :
    let P:=(linear η coV62)^2-A*linear η coT62
    P.natDegree<=32 \/ 64<=P.natDegree:=by
  intro P
  by_cases h:P.natDegree<=32
  . exact Or.inl h
  right
  have nz:P≠0:=by intro eq;rw[eq,natDegree_zero] at h;omega
  have k:P.coeff P.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr nz
  have se:(linear η coV62)^2=linear η (ucw.sq coV62):=by
    unfold linear;rw[lsq]
  have s:Sparse P:=by
    intro n hn nn
    unfold P at nn
    rw[se,coeff_sub,eq_C_of_natDegree_eq_zero ha,coeff_C_mul] at nn
    by_cases x:(linear η (ucw.sq coV62)).coeff n=0
    . exact ueW η coT62 n hn (by intro t;rw[x,t,mul_zero,sub_zero] at nn;contradiction)
    exact ueW _ _ _ hn x
  obtain ⟨j,hj⟩:=s _ (by omega) k
  obtain l|l:=le_or_gt j 5
  . have:=Nat.pow_le_pow_right (by decide:0<2) l
    omega
  have:=Nat.pow_le_pow_right (by decide:0<2) (show 6<=j by omega)
  omega
private theorem uAp5 (η:BF64 →+* F) {e p K A B J:F[X]}
    (en:e≠0) (gap:p.natDegree=e.natDegree+32)
    (k:K.natDegree=0) (a:A.natDegree=0) (b:B.natDegree=0) (j:J.natDegree=0)
    (V W:F[X]) (v:V=e*linear η coV62+p-K*e)
    (w:W=e^2*linear η coW62+p^2-C (η coh62)*p*e-A*(linear η coT62*e^2)-B*(V*e)-J*e^2)
    (d:W.natDegree<2*e.natDegree+64) (q:V.natDegree<=e.natDegree+16):
    W.natDegree<=2*e.natDegree+32:=by
  let P:=(linear η coV62)^2-A*linear η coT62
  let R:=e^2*linear η coW62+(V+K*e)^2-C (η coh62)*p*e-B*(V*e)-J*e^2
  have id:W=P*e^2+R:=by
    unfold P R
    rw[w,v,sub_add_cancel,add_pow_char _ _ 2]
    linear_combination -(linear η coV62*e)^2*CharTwo.two_eq_zero (R:=F[X])
  have dw:(linear η coW62).natDegree<=16:=ujC η coW62 4 (by decide)
  have de:=natDegree_pow e 2
  have d1:(K*e).natDegree<=e.natDegree:=natDegree_mul_le.trans (by omega)
  have d2:(V+K*e).natDegree<=e.natDegree+16:=(natDegree_add_le _ _).trans (max_le q (by omega))
  have dr:R.natDegree<=2*e.natDegree+32:=by
    unfold R
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le ((natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
        (max_le (natDegree_mul_le.trans (by omega)) ?_)) ?_)) ?_)) (natDegree_mul_le.trans (by omega)))
    . rw[natDegree_pow];omega
    . exact natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega))
    . exact natDegree_mul_le.trans ((Nat.add_le_add le_rfl natDegree_mul_le).trans (by omega))
  rcases uDcv η A a with x|x
  . change P.natDegree<=32 at x
    rw[id]
    exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) dr)
  change 64<=P.natDegree at x
  have pn:P≠0:=by intro t;rw[t,natDegree_zero] at x;omega
  have d3:=natDegree_mul pn (pow_ne_zero 2 en)
  rw[id,natDegree_add_eq_left_of_natDegree_lt (by omega)] at d
  omega
private theorem stepD77 : sq coN62 =
 plus (plus zD77 (scale zg77 coT62)) (scale zi77 coN62) := by decide +kernel
theorem closer78 [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (en:e≠0)
    (cop:IsCoprime p e) (he:0<e.natDegree)
    (gap:p.natDegree=e.natDegree+32):
    (QuadInd e (e*linear η high6+p) (linear η low6) \/ Tri77 e (e*linear η high6+p) (linear η low6)) \/ Trunc.Pick η e p:=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,H,u,t,
    dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=uASq η
  let L:=linear η low6
  let R:=e*linear η high6+p
  have dl:L.natDegree=128:=udv η low6 7 ujt.1 ujt.2
  have data:Param120 L T N j k m n:=⟨dl,dt,dn,by rw[ej,natDegree_C],by rw[em,natDegree_C],
    by rw[en0,natDegree_C],pj,pk,pm,pn,ll,by rw[et,add_zero] at tt;exact tt⟩
  have wt:=pow_ne_zero 2 en
  have e2:=natDegree_pow e 2
  obtain ⟨K,dK,dv,nv,_⟩:=drop62 (e*V₀+p) e he
  let V:=e*V₀+p-K*e
  change V.natDegree≠e.natDegree at nv
  have dv1:V.natDegree<=e.natDegree+32:=
    dv.trans ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) gap.le))
  have vn:V≠0:=by
    intro vz
    have nd:e∣p:=⟨K-V₀,by unfold V at vz;linear_combination vz⟩
    have uni:=cop.isUnit_of_dvd' nd (dvd_refl e)
    have:=natDegree_eq_zero_of_isUnit uni
    omega
  have t0:T≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
  have td:=natDegree_mul t0 wt
  let W₁:=e^2*W₀+p^2-H*p*e
  have ds:W₁.natDegree<=2*e.natDegree+64:=by
    unfold W₁
    have:=natDegree_pow p 2
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  obtain ⟨A,dA,la,na,_⟩:=drop62 W₁ (T*e^2) (by omega)
  have dw1:(W₁-A*(T*e^2)).natDegree<2*e.natDegree+64:=by omega
  have dve:=natDegree_mul vn en
  obtain ⟨B,J,dB,dJ,lw,ne,nu⟩:=uAt5 (W₁-A*(T*e^2)) (V*e) (e^2)
    (by omega) (by omega) (by omega)
  let W:=W₁-A*(T*e^2)-B*(V*e)-J*e^2
  have nw:W.natDegree<2*e.natDegree+64:=lw.trans_lt dw1
  change W.natDegree≠(V*e).natDegree at ne
  change W.natDegree≠(e^2).natDegree at nu
  have wn:W≠0:=by
    intro wz
    have nd:e∣p^2:=⟨-e*W₀+H*p+A*T*e+B*V+J*e,by unfold W W₁ at wz;linear_combination wz⟩
    have uni:=cop.pow_left (m:=2)
    have:=natDegree_eq_zero_of_isUnit (uni.isUnit_of_dvd' nd (dvd_refl e))
    omega
  have pv:V=e*linear η coV62+p-K*e:=by rw[<-eV]
  have pw:W=e^2*linear η coW62+p^2-C (η coh62)*p*e-A*(linear η coT62*e^2)-B*(V*e)-J*e^2:=by
    rw[<-eW,<-eh,<-eT]
  by_cases low:V.natDegree<e.natDegree \/ W.natDegree<2*e.natDegree
  . exact .inr (Trunc.pick η he en dK dA dB dJ V W pv pw low)
  left
  have rv:R=V+(a*L+b*T+(c+K))*e:=by
    unfold V L R
    rw[rr]
    ring
  have rw0:R^2=W+(H+B)*(V*e)+(d*L+(g+A)*T+(u+J+H*K))*e^2:=by
    unfold W W₁ V L R
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  have ph':udn (H+B):=u2Q ph (u6g dB)
  have pg':udn (g+A):=u2Q pg (u6g dA)
  have pc':udn (c+K):=u2Q pc (u6g dK)
  have pu':udn (u+J+H*K):=u2Q (u2Q pu (u6g dJ)) (uAiU ph (u6g dK))
  have dh':(H+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  have dg':(g+A).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dg.le dA.le))

  by_cases geom0:3*e.natDegree+32<V.natDegree+W.natDegree ∧ 3*e.natDegree+64≠V.natDegree+W.natDegree
  · left
    have bound:(N*e-0*V).natDegree<=e.natDegree+32:=by
      rw[zero_mul,sub_zero]
      exact natDegree_mul_le.trans (by omega)
    have geom:Deg133 e V W N 0:=by
      refine ⟨en,vn,wn,⟨0,by simp⟩,natDegree_zero,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
    intro t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 rel
    obtain ⟨p0,h0⟩:=cubic83 t0 t4 t8 t12 dl dt pj pk ll
    obtain ⟨p1,h1⟩:=cubic83 t1 t5 t9 t13 dl dt pj pk ll
    obtain ⟨p2,h2⟩:=cubic83 t2 t6 t10 t14 dl dt pj pk ll
    obtain ⟨p3,h3⟩:=cubic83 t3 t7 t11 t15 dl dt pj pk ll
    obtain ⟨q0,q1,q2,q3⟩:=unpack134 data ⟨pa,da⟩ ⟨pb,db⟩ ⟨pd,dd⟩ ⟨pg',dg'⟩ ⟨ph',dh'⟩ pc' pu'
      geom rv rw0 p0 p1 p2 p3 (by unfold L R;linear_combination rel)
    obtain ⟨et0,et4,et8,et12⟩:=h0 q0
    obtain ⟨et1,et5,et9,et13⟩:=h1 q1
    obtain ⟨et2,et6,et10,et14⟩:=h2 q2
    obtain ⟨et3,et7,et11,et15⟩:=h3 q3
    exact ⟨et0,et1,et2,et3,et4,et5,et6,et7,et8,et9,et10,et11,et12,et13,et14,et15⟩

  right
  have lim : V.natDegree<=e.natDegree+16 → W.natDegree<=2*e.natDegree+32 :=
    uAp5 η en gap dK dA dB dJ V W pv pw nw
  let σ:BF64 →+* F[X]:=C.comp η
  have sm (x:BF64):Sm120 (σ x):=by
    obtain ⟨q,y⟩:=IsAlgClosed.exists_pow_nat_eq (η x) (n:=256) (by decide)
    exact ⟨⟨C q,by rw[<-map_pow,y];rfl⟩,natDegree_C _⟩
  have sz:Sm120 (0:F[X]):=⟨⟨0,by simp⟩,natDegree_zero⟩
  have wt0:Tower77 L T N (linear η zD77) j k m n 0 (σ zg77) (σ zi77):=by
    refine ⟨data,by rw[eN];exact udv η coN62 5 (by decide) (by decide +kernel),ujC η zD77 4 (by decide),
      sz,sm _,sm _,?_⟩
    rw[eN,eT,zero_mul,zero_add]
    change (ucw.leval σ coN62 Polynomial.X)^2=_
    rw[<-ucw.lsq,stepD77,ucw.lplus,ucw.lplus,ucw.lscale,ucw.lscale]
    rfl
  apply compose77 (V:=V) (W:=W) wt0 ⟨pa,da⟩ ⟨pb,db⟩ sz pc' ⟨pd,dd⟩ ⟨pg',dg'⟩ sz ⟨ph',dh'⟩ pu'
    en vn wn (by omega) (by omega) (by omega) (by omega) (by omega)
  · simpa only [zero_mul,add_zero] using rv
  · simpa only [zero_mul,add_zero] using rw0
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw uoI ujy
open scoped BigOperators Classical
variable {F : Type} [Field F] [CharP F 2]
private theorem join116 {x y:F[X]}
    (apart:x≠0 -> y≠0 -> x.natDegree≠y.natDegree) :
    (x+y=0 -> x=0 /\ y=0) /\
    (x+y≠0 -> (x≠0 /\ (x+y).natDegree=x.natDegree) \/
       (y≠0 /\ (x+y).natDegree=y.natDegree)):=by
  by_cases hx:x=0
  . simp [hx]
  by_cases hy:y=0
  . simp [hy]
  rcases lt_or_gt_of_ne (apart hx hy) with q|q
  . have t:=(natDegree_add_eq_right_of_natDegree_lt q)
    exact ⟨fun h=>by rw[h,natDegree_zero] at t;omega,fun _=>.inr ⟨hy,t⟩⟩
  . have t:=(natDegree_add_eq_left_of_natDegree_lt q)
    exact ⟨fun h=>by rw[h,natDegree_zero] at t;omega,fun _=>.inl ⟨hx,t⟩⟩
private theorem sum116 {a b c d:F[X]}
    (ab:a≠0 -> b≠0 -> a.natDegree≠b.natDegree)
    (ac:a≠0 -> c≠0 -> a.natDegree≠c.natDegree)
    (ad:a≠0 -> d≠0 -> a.natDegree≠d.natDegree)
    (bc:b≠0 -> c≠0 -> b.natDegree≠c.natDegree)
    (bd:b≠0 -> d≠0 -> b.natDegree≠d.natDegree)
    (cd:c≠0 -> d≠0 -> c.natDegree≠d.natDegree):
    (a+b+c+d=0 -> a=0 /\ b=0 /\ c=0 /\ d=0) /\
    (a+b+c+d≠0 ->
      (a≠0 /\ (a+b+c+d).natDegree=a.natDegree) \/ (b≠0 /\ (a+b+c+d).natDegree=b.natDegree) \/
      (c≠0 /\ (a+b+c+d).natDegree=c.natDegree) \/ (d≠0 /\ (a+b+c+d).natDegree=d.natDegree)):=by
  have x:=join116 ab
  have y:=join116 cd
  have e:a+b≠0 -> c+d≠0 -> (a+b).natDegree≠(c+d).natDegree:=by
    intro u v
    rcases x.2 u with ⟨w,eq⟩|⟨w,eq⟩ <;> rcases y.2 v with ⟨z,ez⟩|⟨z,ez⟩ <;>
      rw[eq,ez]
    . exact ac w z
    . exact ad w z
    . exact bc w z
    . exact bd w z
  have z:=join116 e
  rw [add_assoc (a+b) c d]
  constructor
  . intro t
    have u:=x.1 (z.1 t).1
    exact ⟨u.1,u.2,y.1 (z.1 t).2⟩
  intro t
  rcases z.2 t with ⟨w,eq⟩|⟨w,eq⟩
  . rw[eq]
    rcases x.2 w with u|u
    . exact Or.inl u
    . exact Or.inr (Or.inl u)
  rw[eq]
  exact Or.inr (Or.inr (y.2 w))
variable {L T N D m₀ n₀ r₀ s₀ f₀ g₀ h₀ M U V W P Q R S E J K:F[X]} {i j k:ℕ}
private theorem apart177 (w:Tower77 L T N D m₀ n₀ r₀ s₀ f₀ g₀ h₀)
    (px:Row77 L T N U) (py:Row77 L T N V) (hx:Lead122 U P i) (hy:Lead122 V Q j)
    (ne:i%32≠j%32) (pn:P≠0) (qn:Q≠0):P.natDegree≠Q.natDegree:=by
  have a:=px.mod32 w (hx.nz pn)
  have b:=py.mod32 w (hy.nz qn)
  rw[(hx.2 (hx.nz pn)).2,(hy.2 (hy.nz qn)).2]
  intro t
  apply ne
  have p:=congrArg (fun v:ℕ=>v%32) t
  simpa only [Nat.add_mod _ i 32,Nat.add_mod _ j 32,a,b,zero_add,Nat.mod_mod] using p
private theorem apart146 (dl:L.natDegree=128) (dt:T.natDegree=64)
    (px:span82 L T U) (py:span82 L T V) (hx:Lead122 U P i) (hy:Lead122 V Q j)
    (ne:i%64≠j%64) (pn:P≠0) (qn:Q≠0):P.natDegree≠Q.natDegree:=by
  have a:=px.mod64 dl dt (hx.nz pn)
  have b:=py.mod64 dl dt (hy.nz qn)
  rw[(hx.2 (hx.nz pn)).2,(hy.2 (hy.nz qn)).2]
  intro t
  apply ne
  have p:=congrArg (fun v:ℕ=>v%64) t
  simpa only [Nat.add_mod _ i 64,Nat.add_mod _ j 64,a,b,zero_add,Nat.mod_mod] using p

private theorem asRow {x:F[X]} (q:span82 L T x):Row77 L T N x:=
 ⟨_,0,q,span82.constant L T ⟨0,by simp⟩,by simp⟩
private theorem split177 {Xv Yv Zv A B C₁:F[X]} {α β γ:ℕ}
    (w:Tower77 L T N D m₀ n₀ r₀ s₀ f₀ g₀ h₀)
    (px:Row77 L T N Xv) (py:span82 L T Yv) (pz:span82 L T Zv)
    (hx:Lead122 Xv A α) (hy:Lead122 Yv B β) (hz:Lead122 Zv C₁ γ)
    (xy:α%32≠β%32) (xz:α%32≠γ%32) (yz:β%64≠γ%64)
    (sum:A+B+C₁=0) : Yv=0 /\ Zv=0:=by
  have h:=sum116 (d:=(0:F[X]))
    (apart177 w px (asRow py) hx hy xy)
    (apart177 w px (asRow pz) hx hz xz)
    (fun _ h=>False.elim (h rfl))
    (apart146 w.dl w.dt py pz hy hz yz)
    (fun _ h=>False.elim (h rfl))
    (fun _ h=>False.elim (h rfl))
  have q:=h.1 (by rw[sum,add_zero])
  exact ⟨hy.zz q.2.1,hz.zz q.2.2.1⟩

private theorem liftC {a b o x:F[X]} (w:Tower77 L T N D m₀ n₀ r₀ s₀ f₀ g₀ h₀)
 (pa:Sm120 a) (pb:Sm120 b) (po:Sm120 o) (px:span82 L T x):
 Row77 L T N (x*(a*L+b*T+o*N)):=by
 obtain ⟨z,u,hz,hu,_,eq⟩:=carry77 w.toParam120 pa pb px
 exact ⟨_,_,hz,hu.add (px.scale po.p),by linear_combination eq⟩
theorem rowC {o r a b d g H c u Xv Yv Zv:F[X]}
    (w:Tower77 L T N D m₀ n₀ r₀ s₀ f₀ g₀ h₀)
    (pa:Sm120 a) (pb:Sm120 b) (pd:Sm120 d) (pg:Sm120 g)
    (po:Sm120 o) (pr:Sm120 r) (pH:Sm120 H) (pc:udn c) (pu:udn u)
    (en:E≠0) (vn:V≠0) (wn:W≠0)
    (xy:(2*E.natDegree)%32≠(V.natDegree+E.natDegree)%32)
    (xz:(2*E.natDegree)%32≠W.natDegree%32)
    (yz:(V.natDegree+E.natDegree)%64≠W.natDegree%64)
    (rv:R=V+(a*L+b*T+o*N+c)*E) (sw:R^2=W+H*(V*E)+(d*L+g*T+r*N+u)*E^2)
    (px:Row77 L T N Xv) (py:span82 L T Yv) (pz:span82 L T Zv)
    (rel:Xv*E^2+Yv*R*E+Zv*R^2=0): Xv=0 /\ Yv=0 /\ Zv=0:=by
  have py':=py.add (pz.scale pH.p)

  have h₁:=liftC w pa pb po py'
  have h₂:=liftC w (small77 pd pH pa) (small77 pg pH pb) (small77 pr pH po) pz
  have hx:=((((px.add (asRow (py.scale pc))).add (asRow (pz.scale pu))).add h₁).add h₂)
  have s0:=(lead122 (Xv+Yv*c+Zv*u+(Yv+Zv*H)*(a*L+b*T+o*N)+Zv*((d-H*a)*L+(g-H*b)*T+(r-H*o)*N))).mul (pow_ne_zero 2 en) (natDegree_pow E 2)
  have s1:=((lead122 (Yv+Zv*H)).mul vn rfl).mul en rfl
  have s2:=(lead122 Zv).mul wn rfl
  rw[zero_add] at s0 s1 s2
  have t:=split177 w hx py' pz s0 s1 s2 xy xz yz (by
    linear_combination rel - Yv*E*rv - Zv*sw)
  have yz0:Yv=0:=by simpa[t.2] using t.1
  exact ⟨by simpa[yz0,t.2,en] using rel,yz0,t.2⟩
theorem residualC [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (en:e≠0)
 (cop:IsCoprime p e) (he:0<e.natDegree) (hi:e.natDegree<=10) (gap:p.natDegree=e.natDegree+32):
 Tri77 e (e*linear η high6+p) (linear η low6) \/
 IndC78 e (e*linear η high6+p) (linear η low6):=by
 obtain ⟨T,N,D,j,k,m,n,f,g,i,a,b,o,c,d,s,r,h,u,w,pa,pb,po,pc,pd,ps,pr,ph,pu,na,_,rv,sw⟩:=tower77 η
 have dn:=w.ne
 have nn:N≠0:=by intro t;rw[t,natDegree_zero] at dn;omega
 have de:=natDegree_mul nn en
 obtain ⟨K,dk,le,ne,_⟩:=drop62 p (N*e) (by omega)
 let P:=p-K*(N*e)
 have lt:P.natDegree<e.natDegree+32:=by unfold P;omega
 have eq:p=P+K*(N*e):=by unfold P;ring
 have pk:Sm120 K:=⟨u6g dk,dk⟩
 have pk2:Sm120 (K^2):=by rw[pow_two];exact pk.mul77 pk
 let V:=e*linear η zV77+P
 let W:=e^2*(linear η zW77+K^2*D)+P^2-h*(P*e)
 have vx:(linear η zV77).natDegree=16:=udv η zV77 4 (by decide) (by decide +kernel)
 have wx:(linear η zW77).natDegree=8:=udv η zW77 3 (by decide) (by decide +kernel)

 by_cases low:P.natDegree<=e.natDegree+16
 case neg =>
   left
   have dv:V.natDegree=P.natDegree:=by
     unfold V
     have h:=(natDegree_mul_le (p:=e) (q:=linear η zV77))
     rw[natDegree_add_eq_right_of_natDegree_lt (by omega)]
   have dw:W.natDegree=2*P.natDegree:=by
     have d₀:(linear η zW77+K^2*D).natDegree<=16:=
       (natDegree_add_le _ _).trans (max_le (by omega)
        (natDegree_mul_le.trans (by rw[pk2.d,zero_add];exact w.dd)))
     have d₁:(e^2*(linear η zW77+K^2*D)).natDegree<=2*e.natDegree+16:=
       natDegree_mul_le.trans (Nat.add_le_add (natDegree_pow _ _).le d₀)
     have d₂:(h*(P*e)).natDegree<=P.natDegree+e.natDegree:=
       natDegree_mul_le.trans (by rw[ph.d,zero_add];exact natDegree_mul_le)
     have d₃:=natDegree_pow P 2
     unfold W
     rw[natDegree_sub_eq_left_of_natDegree_lt (by rw[natDegree_add_eq_right_of_natDegree_lt (by omega)];omega),
       natDegree_add_eq_right_of_natDegree_lt (by omega),d₃]
   have vn:V≠0:=by intro t;rw[t,natDegree_zero] at dv;omega
   have wn:W≠0:=by intro t;rw[t,natDegree_zero] at dw;omega
   apply compose77 w pa pb (po.add77 pk) pc (pd.add77 (pk2.mul77 w.pa)) (ps.add77 (pk2.mul77 w.pb))
     (pr.add77 (pk2.mul77 w.pc)) ph pu en vn wn (by omega) (by omega)
     (by omega) (by omega) (by omega)
   . unfold V;rw[rv,eq];ring
   . unfold W V;rw[eq,add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow,sw,
       mul_pow K,mul_pow N,w.nn];ring

 right
 have d₀:(linear η zW77+K^2*D).natDegree<=16:=
   (natDegree_add_le _ _).trans (max_le (by omega)
    (natDegree_mul_le.trans (by rw[pk2.d,zero_add];exact w.dd)))
 have dv:V.natDegree<=e.natDegree+16:=(natDegree_add_le _ _).trans
   (max_le (natDegree_mul_le.trans (by omega)) low)
 have d₂:(h*(P*e)).natDegree<=P.natDegree+e.natDegree:=
     natDegree_mul_le.trans (by rw[ph.d,zero_add];exact natDegree_mul_le)
 have d₃:=natDegree_pow P 2
 have ee:=natDegree_pow e 2
 have dw:W.natDegree<=2*e.natDegree+32:=(natDegree_sub_le _ _).trans
   (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))) (by omega))
 obtain ⟨A,da,la,na,_⟩:=drop62 V e he
 let V':=V-A*e
 have dv':V'.natDegree<=e.natDegree+16:=la.trans dv
 change V'.natDegree≠e.natDegree at na
 have vn:V'≠0:=by
   intro z
   have nd:e∣p:=⟨K*N-linear η zV77+A,by unfold V' V at z; linear_combination eq + z⟩
   have:=natDegree_eq_zero_of_isUnit (cop.isUnit_of_dvd' nd (dvd_refl e))
   omega
 have nn2:=natDegree_mul nn (pow_ne_zero 2 en)
 obtain ⟨B,db,lb,nb,_⟩:=drop62 W (N*e^2) (by omega)
 have ve:=natDegree_mul vn en
 obtain ⟨C₀,J,dc,dj,lw,ne1,ne2⟩:=uAt5 (W-B*(N*e^2)) (V'*e) (e^2)
   (by omega) (by omega) (by omega)
 let W':=W-B*(N*e^2)-C₀*(V'*e)-J*e^2
 have nw:W'.natDegree<2*e.natDegree+32:=lw.trans_lt (by omega)
 change W'.natDegree≠(V'*e).natDegree at ne1
 change W'.natDegree≠(e^2).natDegree at ne2
 have wn:W'≠0:=by
   intro z
   have np:IsCoprime P e:=by
     obtain ⟨x,y,z⟩:=cop
     exact ⟨x,y+x*K*N,by rw[eq] at z;linear_combination z⟩
   have nd:e∣P^2:=⟨-e*(linear η zW77+K^2*D)+h*P+B*N*e+C₀*V'+J*e,by unfold W' W at z;linear_combination z⟩
   have:=natDegree_eq_zero_of_isUnit ((np.pow_left (m:=2)).isUnit_of_dvd' nd (dvd_refl e))
   omega
 intro t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 rel
 have px:=oct77 w t0 t3 t6 t9 t12 0 0 0
 simp only [zero_pow (by decide:256≠0),zero_mul,add_zero] at px
 obtain ⟨py,hy⟩:=cubic83 t1 t4 t7 t10 w.dl w.dt w.pj w.pk w.ll
 obtain ⟨pz,hz⟩:=cubic83 t2 t5 t8 t11 w.dl w.dt w.pj w.pk w.ll
 have sb:Sm120 B:=⟨u6g db,db⟩
 have sc:Sm120 C₀:=⟨u6g dc,dc⟩
 obtain ⟨x0,y0,z0⟩:=rowC (R:=e*linear η high6+p) w pa pb (pd.add77 (pk2.mul77 w.pa)) (ps.add77 (pk2.mul77 w.pb))
   (po.add77 pk) ((pr.add77 (pk2.mul77 w.pc)).add77 sb) (ph.add77 sc)
   (u2Q pc (u6g da)) (u2Q (u2Q pu (u6g dj)) (uAiU ph.p (u6g da)))
   en vn wn (by omega) (by omega) (by omega)
   (by unfold V' V;rw[rv,eq];ring)
   (by unfold W' W V' V;rw[eq,add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow,sw,
     mul_pow K,mul_pow N,w.nn];ring)
   px.1 py pz (by linear_combination rel)
 obtain ⟨e0,e3,e6,e9,e12,_⟩:=px.2 x0
 obtain ⟨e1,e4,e7,e10⟩:=hy y0
 obtain ⟨e2,e5,e8,e11⟩:=hz z0
 exact ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12⟩
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw uoI ujy
open scoped BigOperators Classical
variable {F : Type} [Field F] [CharP F 2]
private theorem u4e_shift {F : Type} [Field F] [CharP F 2] {S : Source F} {h l p h' p' : F[X]}
    (f : Frame S 256 8192 h l p) (hh' : AddPoly h') (ej' : S.J = S.e * h' + p')
    (c' : ℕ) (cc' : max S.e.natDegree p'.natDegree <= c') :
    Packed S 1 0 c' (1 : F[X]) /\ Packed S 1 0 c' h' := by
  have e0 : Packed S 1 0 c' (1 : F[X]) := by
    refine ⟨here S.e, (here_deg S.e).trans ((le_max_left _ _).trans cc'), ?_⟩
    intro R _ _ σ x y nil hJ hU he
    rw [map_one, see_here, pow_one, pow_zero, mul_one, one_mul]
  have e1 : Packed S 1 0 c' h' := by
    refine ⟨here S.e * C h' - here p', ?_, ?_⟩
    . apply (natDegree_sub_le _ _).trans
      apply le_trans _ cc'
      exact max_le (natDegree_mul_le.trans (by rw [natDegree_C, add_zero]; exact (here_deg S.e).trans (le_max_left _ _)))
        ((here_deg p').trans (le_max_right _ _))
    . intro R _ _ σ x y nil hJ hU he
      rw [ej', eval₂_add, eval₂_mul] at hJ
      simp only [pow_one, pow_zero, one_mul, map_sub, map_mul, see_here, see_eval]
      change S.e.eval₂ σ x * (h'.eval₂ σ (x + y)) = _
      rw [hh' R σ x y]
      linear_combination hJ
  exact ⟨e0, e1⟩

private theorem sparseC {p:F[X]} (sp:Sparse p) (z:p.coeff 0=0):AddPoly p:=by
 intro A _ _ σ x y
 have eq:p=∑ n∈p.support,monomial n (p.coeff n):=p.sum_monomial_eq.symm
 rw[eq,eval₂_finsetSum,eval₂_finsetSum,eval₂_finsetSum,<-Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro n hn
 have nz:=mem_support_iff.mp hn
 have np:0<n:=by by_contra! h;rw[show n=0 by omega,z] at nz;contradiction
 obtain ⟨k,hk⟩:=sp n np nz
 rw[eval₂_monomial,eval₂_monomial,eval₂_monomial,hk,add_pow_char_pow _ _ 2,mul_add]
variable {S:Source F} {p:F[X]} {G:Finset F}
theorem auxC (η:BF64 →+* F)
 (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
 (gap:p.natDegree=S.e.natDegree+32) (rare:Trunc.Pick η S.e p):
 ∃ t:ℕ,∃ T H:F[X], H.natDegree=8192 /\ Packed S 1 0 S.e.natDegree 1 /\ Packed S 1 0 S.e.natDegree H /\
       (t=4096 \/ 1024<=t /\ t<=2048) /\
      T.natDegree=256*S.e.natDegree+t /\ Packed S 1 S.ℓ S.e.natDegree T:=by
 obtain ⟨U,R,rl,eq,g⟩:=rare
 have en:=f.en
 have du:U.natDegree=32:=by
   have a: (S.e*U).natDegree=S.e.natDegree+32:=by
     have l:=natDegree_add_le R (S.e*U)
     rw[eq] at l
     have less:R.natDegree<(S.e*U).natDegree:=by omega
     rw[<-eq,natDegree_add_eq_right_of_natDegree_lt less] at gap
     exact gap
   have un:U≠0:=by intro t;rw[t,mul_zero,natDegree_zero] at a;omega
   rw[natDegree_mul en un] at a
   omega
 obtain ⟨a,lead⟩:=Trunc.lead η U du g
 let h:=linear η high6
 let P:=C a*h+U^256
 let l:=linear η low6
 let D:=S.e^256
 let V:=l*D+R^256

 let Q:=U-C (U.coeff 0)
 let H:=h+Q
 have dq:Q.natDegree<=32:=(natDegree_sub_le _ _).trans (max_le du.le (by rw[natDegree_C];decide))
 have aq:AddPoly Q:=by
   apply sparseC
   · intro i hi ne
     apply g.1 i hi
     simpa [Q,coeff_C,hi.ne',Ne.symm hi.ne'] using ne
   · simp[Q]
 have ah:AddPoly H:=by
   intro A _ _ σ x y
   unfold H h
   rw[eval₂_add,eval₂_add,eval₂_add,aq A σ x y,add_linear η high6 A σ x y]
   ring
 let T:=C a*(H*D)+S.U
 change P.natDegree=4096 \/ 1024<=P.natDegree /\ P.natDegree<=2048 at lead
 have hd:h.natDegree=8192:=udv η high6 13 unA.1 unA.2
 have dl:l.natDegree=128:=udv η low6 7 ujt.1 ujt.2
 have dd:D.natDegree=256*S.e.natDegree:=natDegree_pow _ _
 have uv:S.U=V+U^256*D:=by
   unfold V D l
   rw[f.eu,f.len,<-eq,show (R+S.e*U)^256=R^256+(S.e*U)^256 from add_pow_char_pow _ _ 2 8,mul_pow]
   ring
 have dv:V.natDegree<=256*S.e.natDegree+128:=(natDegree_add_le _ _).trans
   (max_le (natDegree_mul_le.trans (by omega)) (by rw[natDegree_pow];omega))

 have dH:H.natDegree=8192:=by unfold H;rw[natDegree_add_eq_left_of_natDegree_lt (by omega),hd]
 have ej:S.J=S.e*H+(R+S.e*C (U.coeff 0)):=by
   rw[f.ej,<-eq];unfold H h Q;ring
 have dr:(R+S.e*C (U.coeff 0)).natDegree<=S.e.natDegree:=(natDegree_add_le _ _).trans
    (max_le rl.le (natDegree_mul_le.trans (by rw[natDegree_C,add_zero])))
 obtain ⟨one,ph⟩:=u4e_shift f ah ej S.e.natDegree (max_le le_rfl dr)
 refine ⟨_,T,H,dH,one,ph,lead,?_,?_⟩
 . have eq':T=P*D+(V+C a*(Q*D)):=by unfold T P H;rw[uv];ring
   have b:(V+C a*(Q*D)).natDegree<=256*S.e.natDegree+128:=
     (natDegree_add_le _ _).trans (max_le dv ((natDegree_C_mul_le _ _).trans
      (natDegree_mul_le.trans (by omega))))
   have dn:D≠0:=pow_ne_zero 256 f.en
   have pn:P≠0:=by intro z;rw[z,natDegree_zero] at lead;omega
   have m:=natDegree_mul pn dn
   rw[eq',natDegree_add_eq_left_of_natDegree_lt (by omega)]
   omega
 obtain ⟨_,_,pu,pd⟩:=f.pack le_rfl
 have pd':Packed S 0 S.ℓ 0 D:=by unfold D;rw[<-f.len];exact pd
 have ta:Packed S 1 S.ℓ S.e.natDegree (H*D):=by simpa using ph.mul pd'
 have tu:Packed S 1 S.ℓ S.e.natDegree S.U:=by simpa using one.mul pu
 exact (ta.scale a).add tu
namespace Trunc
variable {S:Source F} {p h l T H:F[X]} {G:Finset F}
theorem cellC (f:Frame S 256 8192 H l p) (dh:h.natDegree=8192)
 (one:Packed S 1 0 S.e.natDegree 1) (ph:Packed S 1 0 S.e.natDegree h) {t u:ℕ} (ht:0<t)
 (dt:T.natDegree=256*S.e.natDegree+t)
 (pt:Packed S u S.ℓ (u*S.e.natDegree) T)
 (a b i k m:ℕ) (ai:i+u*k<=a) (bk:k<=b):
 let P:=h^i*T^k*(S.e^S.ℓ)^(b-k)*Polynomial.X^m
 Packed S a (b*S.ℓ) (a*S.e.natDegree+m) P /\ P≠0 /\
 P.natDegree=256*b*S.e.natDegree+8192*i+t*k+m:=by
 intro P
 obtain ⟨_,_,pu,pd⟩:=f.pack le_rfl
 have pa:Packed S a (k*S.ℓ) (a*S.e.natDegree) (h^i*T^k):=by
   have q:=(one.pow (a-(i+u*k))).mul ((ph.pow i).mul (pt.pow k))
   rw[one_pow,one_mul,mul_one,mul_one,Nat.mul_comm k u,mul_zero,mul_zero,zero_add,zero_add,
     show k*(u*S.e.natDegree)=u*k*S.e.natDegree by ring,<-add_mul,<-add_mul,Nat.sub_add_cancel ai] at q
   exact q
 have pv:Packed S a (b*S.ℓ) (a*S.e.natDegree) (h^i*T^k*(S.e^S.ℓ)^(b-k)):=by
   have q:=pa.mul (pd.pow (b-k))
   rw[<-add_mul,Nat.add_sub_of_le bk] at q
   simpa only [mul_zero,add_zero] using q
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 have tn:T≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
 have n1:=mul_ne_zero (pow_ne_zero i hn) (pow_ne_zero k tn)
 have n2:=mul_ne_zero n1 (pow_ne_zero (b-k) (pow_ne_zero S.ℓ f.en))
 refine ⟨pv.shift m,mul_ne_zero n2 (pow_ne_zero m X_ne_zero),?_⟩
 unfold P
 rw[natDegree_mul n2 (pow_ne_zero m X_ne_zero),natDegree_mul n1
    (pow_ne_zero (b-k) (pow_ne_zero S.ℓ f.en)),natDegree_mul (pow_ne_zero i hn) (pow_ne_zero k tn)]
 simp only [natDegree_X_pow,natDegree_pow,natDegree_X,mul_one,dh,dt,f.len]
 calc
   _=256*(k+(b-k))*S.e.natDegree+8192*i+t*k+m:=by ring
   _=_:=by rw[Nat.add_sub_of_le bk]
theorem packedC (f:Frame S 256 8192 H l p) (rt:Joint S G) (dh:h.natDegree=8192)
 (one:Packed S 1 0 S.e.natDegree 1) (ph:Packed S 1 0 S.e.natDegree h) {t u:ℕ} (ht:0<t)
 (dt:T.natDegree=256*S.e.natDegree+t)
 (pt:Packed S u S.ℓ (u*S.e.natDegree) T)
 (a b d r n w:ℕ) (i k:Fin n->ℕ)
 (cell:∀ z,i z+u*k z<=a /\ k z<=b)
 (top:∀ z,8192*i z+t*k z<=w)
 (sep:∀ z y:Fin n,∀ m q:ℕ,m<=d -> q<=d ->
    8192*i z+t*k z+m=8192*i y+t*k y+q -> z=y)
 (hr:0<r) (hr':r<=256) (cnt:(a*S.e.natDegree+d+1)*r<n*(d+1)):
 r*G.card<=256*b*S.e.natDegree+w+d:=by
 let B (z:Fin n × Fin (d+1)):=h^(i z.1)*T^(k z.1)*(S.e^S.ℓ)^(b-k z.1)*Polynomial.X^z.2.val
 have row (z:Fin n × Fin (d+1)):=cellC f dh one ph ht dt pt a b (i z.1) (k z.1)
   z.2.val (cell _).1 (cell _).2
 have pk (z):Packed S a (b*S.ℓ) (a*S.e.natDegree+d) (B z):=(row z).1.raise (by omega)
 have nz (z):B z≠0:=(row z).2.1
 have ub (z):(B z).natDegree<=256*b*S.e.natDegree+w+d:=by
   have q:(B z).natDegree=_:=(row z).2.2
   have j:=top z.1
   rw[q];omega
 have distinct:Function.Injective (fun z=>(B z).natDegree):=by
   rintro ⟨z,m⟩ ⟨y,q⟩ eq
   have q1:=(row (z,m)).2.2
   have q2:=(row (y,q)).2.2
   change (B (z,m)).natDegree=(B (y,q)).natDegree at eq
   rw[q1,q2] at eq
   change 256*b*S.e.natDegree+8192*i z+t*k z+m.val=256*b*S.e.natDegree+8192*i y+t*k y+q.val at eq
   have e:z=y:=sep z y m.val q.val (by omega) (by omega) (by omega)
   rw[e] at eq
   have u:m=q:=Fin.ext (by omega)
   exact Prod.ext e u
 obtain ⟨Q,qn,qd,hq⟩:=interpolateWith S B a (b*S.ℓ) (a*S.e.natDegree+d) r _ pk ub
   (sep189 B nz distinct) (by rw[f.len];exact hr') (by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_fin];exact cnt)
 have card:=cut_card (S:=S) (show Cut S ((256*b*S.e.natDegree+w+d)/r) from
     ⟨r,hr,Q,qn,by exact qd.trans_lt ((Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _)),hq⟩) rt
 exact (Nat.le_div_iff_mul_le hr).mp card |>.trans' (Nat.mul_comm _ _).le
end Trunc
theorem freshC (η:BF64 →+* F)
 (f:Frame S 256 8192 (linear η high6) (linear η low6) p) (rt:Joint S G)
 (gap:p.natDegree=S.e.natDegree+32) (lo:43<=p.natDegree) (hi:p.natDegree<=68)

 (rare:Trunc.Pick η S.e p):
 2304*G.card<=4194304+524*S.U.natDegree ∨ 3072*G.card<=9895936+328*S.U.natDegree:=by
 obtain ⟨t,T,H,dh,one,ph,e,dt,pt⟩:=auxC η f gap rare
 have top:=f.top
 have use:=Trunc.packedC f rt dh one ph (by omega:0<t) dt (u:=1) (by rw[one_mul];exact pt)
 rcases e with rfl|⟨d,dt'⟩
 . let i (z:Fin 13):=z.val/2
   let k (z:Fin 13):=z.val%2
   have q:=use 6 1 (72*S.e.natDegree) 12 13 49152 i k
      (by unfold i k;decide) (by unfold i k;decide)
      (by intro z y m n hm hn eq;unfold i k at eq;apply Fin.ext;omega)
      (by decide) (by decide) (by omega)
   omega
 let i (z:Fin 12):=if z.val=11 then 4 else z.val/3
 let k (z:Fin 12):=if z.val=11 then 0 else z.val%3
 have c:∀ z,i z+1*k z<=4 /\ k z<=2:=by unfold i k;decide
 have high (z):8192*i z+t*k z<=32768:=by
   have l:=c z
   have m:=Nat.mul_le_mul_right (k z) dt'
   omega
 have sep (z y:Fin 12) (m n:ℕ) (hm:m<=12*S.e.natDegree) (hn:n<=12*S.e.natDegree)
   (eq:8192*i z+t*k z+m=8192*i y+t*k y+n):z=y:=by
   have l:=Nat.mul_le_mul_left t (c z).2
   have r:=Nat.mul_le_mul_left t (c y).2
   have iz:i z=i y:=by omega
   have kz:k z=k y:=by
     rcases lt_trichotomy (k z) (k y) with h|h|h
     . have:=Nat.mul_le_mul_left t (show k z+1<=k y by omega)
       rw[mul_add,mul_one] at this;omega
     . exact h
     have:=Nat.mul_le_mul_left t (show k y+1<=k z by omega)
     rw[mul_add,mul_one] at this;omega
   exact (show ∀ z y,i z=i y -> k z=k y -> z=y by unfold i k;decide) z y iz kz
 have q:=use 4 2 (12*S.e.natDegree) 9 12 32768 i k c high sep (by decide) (by decide) (by omega)
 omega
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw uoI ujy
open scoped BigOperators Classical
variable {F : Type} [Field F] [CharP F 2]
variable {S:Source F} {p:F[X]} {G:Finset F}

theorem jointC78 [IsAlgClosed F] (η:BF64 →+* F)
 (f:Frame S 256 8192 (linear η high6) (linear η low6) p) (rt:Joint S G):
 S.U.natDegree<=9216 \/ 17664<=S.U.natDegree \/ S.U.natDegree<=256*S.e.natDegree+4096 \/ 16384+256*S.e.natDegree<=S.U.natDegree \/ 3840*G.card<=6291456+813*S.U.natDegree \/ 5888*G.card<=4194304+1838*S.U.natDegree \/ 2304*G.card<=4194304+524*S.U.natDegree \/ (11008<=S.U.natDegree /\ 3072*G.card<=9895936+328*S.U.natDegree) \/ (S.U.natDegree<=10752 /\ 3072*G.card<=2097152+1048*S.U.natDegree):=by
 have top:=f.top
 by_cases mid:9216<S.U.natDegree ∧ S.U.natDegree<17664 ∧ p.natDegree=S.e.natDegree+32
 case neg =>
   have q:=degree77 η f rt
   omega
 have gap:=mid.2.2
 have hd:=udv η high6 13 unA.1 unA.2
 have cop:IsCoprime p S.e:=by
   obtain ⟨a,b,ab⟩:=f.red
   rw[f.ej] at ab
   refine ⟨a,a*linear η high6+b,?_⟩
   linear_combination ab
 by_cases hi:S.e.natDegree<=10
 · rcases residualC η f.en cop (by omega) hi gap with h|h
   · have := oct.grid77 f rt hd h
     omega
   have := gC.gridC78 f (by omega) rt hd h
   omega
 rcases closer78 η f.en cop (by omega) gap with (h|h)|h
 · have := grid127 f rt hd h
   omega
 · have := oct.grid77 f rt hd h
   omega
 have := freshC η f rt gap (by omega) (by omega) h
 omega
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ucw
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
local notation "emb" => (algebraMap BF64 K)
private theorem uA3D (xs:List BF64) :
 (linear emb xs).map jK = linear ((jK).comp emb) xs:=by
 have e:(mapRingHom jK).comp (C.comp emb) = C.comp ((jK).comp emb):=by ext;simp
 unfold linear
 have h:=leval_map (C.comp emb) (mapRingHom jK) xs (Polynomial.X:K[X])
 rw[e] at h
 simpa using h
theorem Frame.jointBoundC78 {S:Source K} {p:K[X]}
 (f:Frame S 256 8192 (linear emb high6) (linear emb low6) p):
 ∃ M:ℕ,Witness S M ∧ (S.U.natDegree<=9216 \/ 17664<=S.U.natDegree \/ S.U.natDegree<=256*S.e.natDegree+4096 \/ 16384+256*S.e.natDegree<=S.U.natDegree \/ 3840*M<=6291456+813*S.U.natDegree \/ 5888*M<=4194304+1838*S.U.natDegree \/ 2304*M<=4194304+524*S.U.natDegree \/ (11008<=S.U.natDegree /\ 3072*M<=9895936+328*S.U.natDegree) \/ (S.U.natDegree<=10752 /\ 3072*M<=2097152+1048*S.U.natDegree)):=by
 let A:Source L:=⟨S.e.map jK,S.J.map jK,S.U.map jK,S.ℓ⟩
 have un:A.U≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
 have cop:IsCoprime A.J A.e:=f.red.map (mapRingHom jK)
 have cr:IsCoprime A.U (A.e^A.ℓ):=by
  change IsCoprime (S.U.map jK) ((S.e.map jK)^S.ℓ)
  rw[<-Polynomial.map_pow]
  exact f.redU.map (mapRingHom jK)
 have raw:Frame A 256 8192 (linear ((jK).comp emb) high6) (linear ((jK).comp emb) low6) (p.map jK):=by
  refine ⟨f.len,f.pow,(Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
   (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en,un,cop,cr,add_linear _ _,add_linear _ _,?_,?_,?_,?_⟩
  .change S.J.map jK=_
   rw[f.ej,Polynomial.map_add,Polynomial.map_mul,uA3D]
  .change S.U.map jK=_
   rw[f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,uA3D]
  .change (S.J.map jK).natDegree=(S.e.map jK).natDegree+8192
   rw[natDegree_map,natDegree_map,f.jd]
  .change (S.U.map jK).natDegree=max (256*(S.e.map jK).natDegree+256/2) (256*(p.map jK).natDegree)
   rw[natDegree_map,natDegree_map,natDegree_map,f.top]
 let R:=A.U.roots.toFinset.filter (fun x=>A.J.eval x=0)
 have rt:ujy.Joint A R:=by
  intro x hx
  obtain ⟨u,v⟩:=Finset.mem_filter.mp hx
  have hu: A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
  refine ⟨v,hu,?_⟩
  intro ne
  obtain ⟨b,c,eq⟩:=cop
  have hh:=congrArg (Polynomial.eval x) eq
  simp [eval_add,eval_mul,v,ne] at hh
 have nd:A.U.natDegree=S.U.natDegree:=natDegree_map jK
 have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
 have estimate:=rect75.jointC78 _ raw rt
 rw[nd,ne] at estimate
 refine ⟨R.card,?_,estimate⟩
 let Q:=∏ a∈R,(Polynomial.X-C a)
 have qn:Q≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
 have qd:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a=>a)
 refine ⟨1,by decide,Q,qn,by omega,?_⟩
 intro x hx hu
 have mem:x∈R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr hu),hx⟩
 apply (rootMultiplicity_pos qn).mpr
 exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ mem)
end
end ProximityPrize.SubmissionBinaryLower.ucG
