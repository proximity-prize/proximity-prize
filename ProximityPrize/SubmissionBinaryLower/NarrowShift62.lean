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
private lemma uq5_G (e:ℕ) [PerfectRing F 2](i:ℕ)(p:F[X]) :
    ∃ q:F[X],residue (2 ^ e) i p = Polynomial.X ^ i * q ^ (2 ^ e):=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,ea⟩:=hp;obtain ⟨b,eb⟩:=hq
    exact ⟨a + b,by rw [residue_add,ea,eb,add_pow_char_pow _ _ 2,mul_add]⟩
  | monomial n c =>
    have l : (2 ^ e:ℕ) ≠ 0:=pow_ne_zero e (by decide)
    by_cases f : n % 2 ^ e = i
    . have h : residue (2 ^ e) i (monomial n c) = monomial n c:=by
        ext j;by_cases k : n = j
        . subst j;simp [coeff_residue,f]
        . simp [coeff_residue,coeff_monomial,k]
      let z:=((frobeniusEquiv F 2).symm^[e]) c;have d : z ^ (2 ^ e) = c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c e;refine ⟨C z * Polynomial.X ^ (n / 2 ^ e),?_⟩
      have g : i + n / 2 ^ e * 2 ^ e = n:=by
        have:=Nat.div_add_mod n (2 ^ e);rw [Nat.mul_comm,f] at this;omega
      rw [h,<- C_mul_X_pow_eq_monomial,mul_pow,<- map_pow,d,<- pow_mul,mul_left_comm,<- pow_add,g]
    . refine ⟨0,?_⟩
      rw [zero_pow l,mul_zero];ext j;by_cases k : n = j
      . subst j;simp [coeff_residue,f]
      . simp [coeff_residue,coeff_monomial,k]
private def projectG (q i:ℕ)(p:F[X][X]) : F[X][X] :=
  AddMonoidAlgebra.ofCoeff (p.coeff.filter (fun n=>n % q = i))
private lemma uAWW_G (q i:ℕ)(p:F[X][X])(n:ℕ) :
    (projectG q i p).coeff n = if n % q = i then p.coeff n else 0:=by
  rw [projectG,AddMonoidAlgebra.coeff_ofCoeff,Finsupp.filter_apply]
private lemma uAkl_G (q i:ℕ)(p r:F[X][X]) :
    projectG q i (p + r) = projectG q i p + projectG q i r:=by
  ext n;simp only[uAWW_G,coeff_add];split_ifs <;> simp
private lemma uBCQ_G (q i:ℕ)(a:F[X])(p:F[X][X]) :
    projectG q i (C a * p) = C a * projectG q i p:=by
  ext n;simp only[uAWW_G,coeff_C_mul];split_ifs <;> simp
private lemma uDAP_G (q i:ℕ)(p:F[X][X]) :
    projectG q i (X ^ q * p) = X ^ q * projectG q i p:=by
  ext n;simp only[uAWW_G,coeff_X_pow_mul']
  by_cases a : q <= n
  . have b : (n - q) % q = n % q:=by
      rw [<- Nat.add_mod_right (n - q) q,Nat.sub_add_cancel a]
    by_cases c : n % q = i <;> simp [a,c,b]
  . simp [a]
private lemma uBCS_G (e i:ℕ) {p:F[X][X]}(a : (X + C X) ^ (2 ^ e) ∣ p) :
    (projectG (2 ^ e) i p).eval X = 0:=by
  obtain ⟨v,rfl⟩:=a;rw [add_pow_char_pow _ _ 2,add_mul,<- map_pow,uAkl_G,uDAP_G,uBCQ_G];simp [CharTwo.add_self_eq_zero]
private lemma uBCR_G (q i:ℕ)(p a:F[X]) :
    (projectG q i (C a * here p)).eval X = a * residue q i p:=by
  have b : projectG q i (here p) = here (residue q i p):=by
    ext n;simp only[uAWW_G,here,coeff_map,coeff_residue];split_ifs <;> simp
  rw [uBCQ_G,b,eval_mul,eval_C,here,eval_map,eval₂_C_X]
private lemma swapHere (p:F[X]) : Bivariate.swap (here p) = C p:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>simp only[here,Polynomial.map_add,map_add] at *;rw [hp,hq]
  | monomial j x =>
    rw [<- C_mul_X_pow_eq_monomial]
    simp only[here,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
      map_mul,map_pow,Bivariate.swap_C_C,Bivariate.swap_Y]
private lemma swapStep (p:F[X]) : Bivariate.swap (step p) = step p:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>simp only[step,here,Polynomial.map_add,add_comp,map_add] at *;rw [hp,hq]
  | monomial j x =>
    rw [<- C_mul_X_pow_eq_monomial]
    simp only[step,here,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
      mul_comp,C_comp,pow_comp,X_comp,map_mul,map_pow,map_add,Bivariate.swap_C_C,
      Bivariate.swap_Y,Bivariate.swap_C,add_comm]
private theorem swapCoeff (p : F[X][X])(i j : ℕ) :
    ((Bivariate.swap p).coeff i).coeff j = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only[map_add, coeff_add, hp, hq]
  | monomial n p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only[map_add, coeff_add, hp, hq]
    | monomial m c =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases a : m = i <;> by_cases b : n = j <;> simp [coeff_monomial, Finsupp.single_apply, *]
private lemma allShift_G (q:ℕ) {R:Finset F}(P:F[X][X])(a : (Bivariate.swap P).natDegree < R.card)(b : ∀ x ∈ R,X ^ q ∣ P.map (evalRingHom x)) :
    (X + C X) ^ q ∣ taylorAlgHom X P:=by
  have u:X ^ q ∣ P:=by
    apply X_pow_dvd_iff.mpr;intro j hj
    apply vanish_on _ R
    . apply lt_of_le_of_lt _ a
      apply natDegree_le_iff_coeff_eq_zero.mpr;intro i hi
      rw [<- swapCoeff,coeff_eq_zero_of_natDegree_lt hi,coeff_zero]
    . intro x hx
      have h:=X_pow_dvd_iff.mp (b x hx) j hj;simpa using h
  simpa using _root_.map_dvd (taylorAlgHom X) u
variable {S:Source F} {p h l:F[X]}
private def locG (a b:ℕ)(w:Fin (a + 1) -> Fin (b + 1) -> F[X])(e p h l:F[X]) : F[X][X] :=
  ∑ i,∑ j,step (w i j) * (C e * here h + C p) ^ i.val * C e ^ (a - i.val) * here l ^ j.val
private lemma locG_deg {a b:ℕ} {w:Fin (a + 1) -> Fin (b + 1) -> F[X]} {e:F[X]} {k d:ℕ}(g : ∀ i j,(w i j).natDegree <= k)(c : e.natDegree <= d)(f : p.natDegree <= d) :
    (Bivariate.swap (locG a b w e p h l)).natDegree <= k + a * d:=by
  simp only[locG,map_sum,map_mul,map_add,map_pow,swapStep,swapHere,Bivariate.swap_C];apply natDegree_sum_le_of_forall_le;intro i _
  apply natDegree_sum_le_of_forall_le;intro j _
  have m : (here e * C h + here p).natDegree <= d :=
    (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans
      (by rw [natDegree_C,add_zero];exact (here_deg e).trans c)) ((here_deg p).trans f))
  apply natDegree_mul_le.trans;rw [natDegree_pow,natDegree_C,mul_zero,add_zero];apply natDegree_mul_le.trans;rw [natDegree_pow];apply (Nat.add_le_add natDegree_mul_le (Nat.mul_le_mul_left _ ((here_deg e).trans c))).trans;rw [natDegree_pow];apply (Nat.add_le_add_right (Nat.add_le_add ((step_deg _).trans (g i j)) (Nat.mul_le_mul_left _ m)) _).trans;rw [add_assoc,<- add_mul,show i.val + (a - i.val) = a by have:=i.isLt;omega]
private lemma evalLocG {A:Type} [CommRing A](σ:F →+* A)(x y:A)(a b:ℕ)(w:Fin (a + 1) -> Fin (b + 1) -> F[X])(e p h l:F[X]) :
    see σ y x (locG a b w e p h l) =
    ∑ i,∑ j,(w i j).eval₂ σ (x + y) * (e.eval₂ σ x * h.eval₂ σ y + p.eval₂ σ x) ^ i.val *
      (e.eval₂ σ x) ^ (a - i.val) * (l.eval₂ σ y) ^ j.val:=by
  simp only[locG,map_sum,map_mul,map_add,map_pow,see_here,see_step,see_eval,add_comm]
private lemma locG_zero (e D a b:ℕ) {w:Fin (a + 1) -> Fin (b + 1) -> F[X]}(f:Frame S (2 ^ e) D h l p)(m : (∑ i,∑ j,w i j * h ^ i.val * S.U ^ j.val * (S.e ^ (2 ^ e)) ^ (b - j.val)) = 0)(x:F)(d:S.J.eval x = 0 /\ S.U.eval x = 0 /\ S.e.eval x ≠ 0) :
    X ^ (2 ^ e) ∣ (locG a b w S.e p h l).map (evalRingHom x):=by
  let I:=Ideal.span ({(X:F[X]) ^ (2 ^ e)} : Set F[X]);let A:=F[X] ⧸ I;let q:F[X] →+* A:=Ideal.Quotient.mk I;rw [<- Ideal.mem_span_singleton,<- Ideal.Quotient.eq_zero_iff_mem];change q _ = 0;rcases subsingleton_or_nontrivial A with hs | ht
  . exact Subsingleton.elim _ _
  letI:Nontrivial A:=ht
  let σ:F →+* A:=q.comp C;let y:=q X;let α:=σ x
  haveI:CharP A 2:=charP_of_injective_ringHom σ.injective 2
  have c : y ^ (2 ^ e) = 0:=by
    unfold y;rw [<- map_pow]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
  have ev (t:F[X]) : t.eval₂ σ α = σ (t.eval x):=eval₂_at_apply _ _;have r:IsUnit (S.e.eval₂ σ α):=by rw [ev];exact (isUnit_iff_ne_zero.mpr d.2.2).map σ
  have o:S.e.eval₂ σ α * h.eval₂ σ α = p.eval₂ σ α:=by
    have z:S.J.eval₂ σ α = 0:=by rw [ev,d.1,map_zero]
    rw [f.ej,eval₂_add,eval₂_mul,mul_comm] at z;simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
  have n:S.e.eval₂ σ α * h.eval₂ σ y + p.eval₂ σ α = S.e.eval₂ σ α * h.eval₂ σ (α + y):=by
    rw [f.high A σ α y,<- o,mul_add,add_comm]
  have u:S.U.eval₂ σ (α + y) = l.eval₂ σ y * (S.e.eval₂ σ α) ^ (2 ^ e):=by
    have z:S.U.eval₂ σ α = 0:=by rw [ev,d.2.1,map_zero]
    rw [f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow] at z
    rw [f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,f.low A σ α y,
      step_pow σ α y e c,step_pow σ α y e c]
    linear_combination z
  have k : (q.comp (mapRingHom (evalRingHom x))) = (see σ y α):=by
    ext <;> simp [see,σ,α,y]
  change (q.comp (mapRingHom (evalRingHom x))) (locG a b w S.e p h l) = 0;rw [k,evalLocG,n];apply (r.pow (2 ^ e * b)).mul_right_inj.mp;rw [mul_zero];have g:=congrArg (eval₂RingHom σ (α + y)) m;simp only[map_zero,map_sum,map_mul,map_pow,coe_eval₂RingHom,u,step_pow σ α y e c] at g;rw [<- mul_zero ((S.e.eval₂ σ α) ^ a),<- g];simp only[Finset.mul_sum];apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  rw [mul_pow,mul_pow];have ri : i.val + (a - i.val) = a:=by have:=i.isLt;omega
  have rj : j.val + (b - j.val) = b:=by have:=j.isLt;omega
  generalize (S.e.eval₂ σ α) = v
  have s : v ^ i.val * v ^ (a - i.val) = v ^ a:=by rw [<- pow_add,ri]
  have j2 : (v ^ (2 ^ e)) ^ j.val * (v ^ (2 ^ e)) ^ (b - j.val) = v ^ (2 ^ e * b):=by
    rw [<- pow_add,rj,<- pow_mul]
  linear_combination (w i j).eval₂ σ (α + y) * (h.eval₂ σ (α + y)) ^ i.val * (l.eval₂ σ y) ^ j.val *
    (v ^ (2 ^ e * b) * s - v ^ a * j2)
private lemma undo (p:F[X]) : taylorAlgHom X (step p) = here p:=by
  change taylor X (taylor X (here p)) = _;rw [taylor_taylor,CharTwo.add_self_eq_zero,taylor_zero]
private lemma spread (p:F[X])(e:AddPoly p) :
    taylorAlgHom X (here p) = C p + here p:=by
  have a:=e (F[X][X]) (C.comp C) (C X) X
  have b : eval₂RingHom ((C:F[X] →+* F[X][X]).comp C) (C X) =
    C.comp (RingHom.id F[X]):=by ext <;> simp
  have c : eval₂RingHom ((C:F[X] →+* F[X][X]).comp C) X = mapRingHom C:=by ext <;> simp
  have d : eval₂RingHom ((C:F[X] →+* F[X][X]).comp C) (C X + X) =
    (taylorAlgHom X).toRingHom.comp (mapRingHom C):=by
    have f (v:F[X][X]) : (taylorAlgHom X) v = taylor X v:=rfl
    ext <;> simp [f,taylor_apply,add_comm]
  exact (DFunLike.congr_fun d p).symm.trans (a.trans
    (congrArg₂ (· + ·) (DFunLike.congr_fun b p) (DFunLike.congr_fun c p)))
private lemma interpG (e D a b c k d:ℕ) {R:Finset F}(f:Frame S (2 ^ e) D h l p)(rt:Joint S R)(n : h.natDegree = D)(hD : 0 < D)(de:S.e.natDegree <= c)(dp : p.natDegree <= c)(o : 0 < d)(aa : d <= 2 ^ e)(x : (a * c + k + 1) * d < (a + 1) * ((b + 1) * (k + 1)))(s : ∀ w:Fin (a + 1) -> Fin (b + 1) -> F[X],
      (∀ i j,(w i j).natDegree <= k) ->
      (∑ i,∑ j,w i j * h ^ i.val * S.U ^ j.val * (S.e ^ (2 ^ e)) ^ (b - j.val)) = 0 ->
      ∀ i j,w i j = 0) :
    d * R.card <= a * D + b * S.U.natDegree + k:=by
  have top:=f.top
  have m:=f.u4e n hD c (max_le de dp)
  obtain ⟨_,_,pu,pv⟩:=f.pack le_rfl
  let B (z:Fin (a + 1) × Fin (b + 1) × Fin (k + 1)) : F[X] :=
    h ^ z.1.val * S.U ^ z.2.1.val * (S.e ^ (2 ^ e)) ^ (b - z.2.1.val) * X ^ z.2.2.val
  have pk (z) : Packed S a (b * S.ℓ) (a * c + k) (B z):=by
    have p1:Packed S a 0 (a * c) (h ^ z.1.val):=by
      have q:=(m.1.pow (a - z.1.val)).mul (m.2.pow z.1.val)
      have g : z.1.val <= a:=Nat.lt_succ_iff.mp z.1.isLt
      rw [one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
        <- add_mul,Nat.sub_add_cancel g] at q
      exact q
    have p2:Packed S 0 (b * S.ℓ) 0 (S.U ^ z.2.1.val * (S.e ^ (2 ^ e)) ^ (b - z.2.1.val)):=by
      have q:=(pu.pow z.2.1.val).mul (pv.pow (b - z.2.1.val))
      have g : z.2.1.val <= b:=Nat.lt_succ_iff.mp z.2.1.isLt
      rw [mul_zero,mul_zero,zero_add,<- add_mul,Nat.add_sub_of_le g,f.len] at q
      rw [f.len];exact q
    simpa only [B,add_zero,zero_add,<- mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
      (c':=a * c + k) (by have:=z.2.2.isLt;omega)
  have deg (z) : (B z).natDegree <= a * D + b * S.U.natDegree + k:=by
    have d1 : (h ^ z.1.val).natDegree <= a * D:=by
      rw [natDegree_pow,n];exact Nat.mul_le_mul_right D (Nat.lt_succ_iff.mp z.1.isLt)
    have d2 : (S.U ^ z.2.1.val * (S.e ^ (2 ^ e)) ^ (b - z.2.1.val)).natDegree <= b * S.U.natDegree:=by
      apply natDegree_mul_le.trans
      rw [natDegree_pow,natDegree_pow,natDegree_pow]
      have ab : 2 ^ e * S.e.natDegree <= S.U.natDegree:=by omega
      have h1 : (b - z.2.1.val) * (2 ^ e * S.e.natDegree) <= (b - z.2.1.val) * S.U.natDegree :=
        Nat.mul_le_mul_left _ ab
      have h2 : z.2.1.val + (b - z.2.1.val) = b:=Nat.add_sub_of_le (Nat.lt_succ_iff.mp z.2.1.isLt)
      calc z.2.1.val * S.U.natDegree + (b - z.2.1.val) * (2 ^ e * S.e.natDegree)
          <= z.2.1.val * S.U.natDegree + (b - z.2.1.val) * S.U.natDegree:=Nat.add_le_add_left h1 _
        _ = b * S.U.natDegree:=by rw [<- add_mul,h2]
    unfold B
    rw [mul_assoc (h ^ z.1.val) (S.U ^ z.2.1.val)]
    exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add d1 d2))
      (by rw [natDegree_X_pow];have:=z.2.2.isLt;omega))
  have v (w:Fin (a + 1) × Fin (b + 1) × Fin (k + 1) -> F) (nz : w ≠ 0) :
      (∑ z,C (w z) * B z) ≠ 0:=by
    intro g
    let r (i:Fin (a + 1)) (j:Fin (b + 1)) : F[X]:=row (fun t:Fin (k + 1)=>w (i,j,t))
    have ac : (∑ i,∑ j,r i j * h ^ i.val * S.U ^ j.val * (S.e ^ (2 ^ e)) ^ (b - j.val)) = 0:=by
      rw [<- g,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl;intro i _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl;intro j _
      unfold r row
      rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl;intro t _
      unfold B;ring
    have zr:=s r (fun _ _=>row_deg _) ac
    apply nz;funext ⟨i,j,t⟩
    exact row_zero (fun t:Fin (k + 1)=>w (i,j,t)) (zr i j) t
  have cnt : (a * c + k + 1) * d < Fintype.card (Fin (a + 1) × Fin (b + 1) × Fin (k + 1)):=by
    simpa only [Fintype.card_prod,Fintype.card_fin] using x
  obtain ⟨Q,qn,qd,cut⟩:=interpolateWith S B a (b * S.ℓ) (a * c + k) d _ pk deg v
    (by rw [f.len];exact aa) cnt
  have y : a * D + b * S.U.natDegree + k < ((a * D + b * S.U.natDegree + k) / d + 1) * d:=by
    rw [add_mul,one_mul,Nat.mul_comm _ d]
    have h1:=Nat.div_add_mod (a * D + b * S.U.natDegree + k) d
    have h2:=Nat.mod_lt (a * D + b * S.U.natDegree + k) o
    omega
  have bound:Cut S ((a * D + b * S.U.natDegree + k) / d):=⟨d,o,Q,qn,qd.trans_lt y,cut⟩
  exact (Nat.mul_le_mul_left d (cut_card bound rt)).trans (Nat.mul_div_le _ _)
private abbrev IndepG (q:ℕ)(e r L:F[X]) : Prop :=
  ∀ a b c d f g h i j:F[X],
    a ^ q * e ^ 2 + b ^ q * r * e + c ^ q * r ^ 2 + d ^ q * L * e ^ 2 + f ^ q * L * r * e +
      g ^ q * L * r ^ 2 + h ^ q * L ^ 2 * e ^ 2 + i ^ q * L ^ 2 * r * e + j ^ q * L ^ 2 * r ^ 2 = 0 ->
    a = 0 /\ b = 0 /\ c = 0 /\ d = 0 /\ f = 0 /\ g = 0 /\ h = 0 /\ i = 0 /\ j = 0
def Independent (e r L:F[X]) : Prop :=
  ∀ a b c d f g h i j:F[X],
    a ^ 256 * e ^ 2 + b ^ 256 * r * e + c ^ 256 * r ^ 2 + d ^ 256 * L * e ^ 2 + f ^ 256 * L * r * e +
      g ^ 256 * L * r ^ 2 + h ^ 256 * L ^ 2 * e ^ 2 + i ^ 256 * L ^ 2 * r * e + j ^ 256 * L ^ 2 * r ^ 2 = 0 ->
    a = 0 /\ b = 0 /\ c = 0 /\ d = 0 /\ f = 0 /\ g = 0 /\ h = 0 /\ i = 0 /\ j = 0
def Independent128 (e r L:F[X]) : Prop :=
  ∀ a b c d f g h i j:F[X],
    a ^ 128 * e ^ 2 + b ^ 128 * r * e + c ^ 128 * r ^ 2 + d ^ 128 * L * e ^ 2 + f ^ 128 * L * r * e +
      g ^ 128 * L * r ^ 2 + h ^ 128 * L ^ 2 * e ^ 2 + i ^ 128 * L ^ 2 * r * e + j ^ 128 * L ^ 2 * r ^ 2 = 0 ->
    a = 0 /\ b = 0 /\ c = 0 /\ d = 0 /\ f = 0 /\ g = 0 /\ h = 0 /\ i = 0 /\ j = 0
private def expand (e r L a b c d f g h i j:F[X]) : F[X][X] :=
  C (e ^ 2) * here a + C (r * e) * here b + C (r ^ 2) * here c +
  C (L * e ^ 2) * here d + C (L * r * e) * here f + C (L * r ^ 2) * here g +
  C (L ^ 2 * e ^ 2) * here h + C (L ^ 2 * r * e) * here i + C (L ^ 2 * r ^ 2) * here j
private lemma kill_G (e:ℕ) [PerfectRing F 2] {m r L:F[X]}(q:IndepG (2 ^ e) m r L)(a b c d f g h i j:F[X])(s : (X + C X) ^ (2 ^ e) ∣ expand m r L a b c d f g h i j) :
    a = 0 /\ b = 0 /\ c = 0 /\ d = 0 /\ f = 0 /\ g = 0 /\ h = 0 /\ i = 0 /\ j = 0:=by
  have o : (2 ^ e:ℕ) ≠ 0:=pow_ne_zero e (by decide)
  have k (t:ℕ) :
      residue (2 ^ e) t a = 0 /\ residue (2 ^ e) t b = 0 /\ residue (2 ^ e) t c = 0 /\
      residue (2 ^ e) t d = 0 /\ residue (2 ^ e) t f = 0 /\ residue (2 ^ e) t g = 0 /\
      residue (2 ^ e) t h = 0 /\ residue (2 ^ e) t i = 0 /\ residue (2 ^ e) t j = 0:=by
    have z:=uBCS_G e t s;simp only[expand,uAkl_G,eval_add,uBCR_G] at z;obtain ⟨a',ha⟩:=uq5_G e t a;obtain ⟨b',hb⟩:=uq5_G e t b;obtain ⟨c',hc⟩:=uq5_G e t c
    obtain ⟨d',hd⟩:=uq5_G e t d;obtain ⟨f',hf⟩:=uq5_G e t f;obtain ⟨g',hg⟩:=uq5_G e t g
    obtain ⟨h',hh⟩:=uq5_G e t h;obtain ⟨i',hi⟩:=uq5_G e t i;obtain ⟨j',hj⟩:=uq5_G e t j
    rw [ha,hb,hc,hd,hf,hg,hh,hi,hj] at z ⊢
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=q a' b' c' d' f' g' h' i' j' (by
      apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R:=F)));linear_combination z)
    simp [zero_pow o]
  have l (v:F[X]) (z : ∀ t,residue (2 ^ e) t v = 0) : v = 0:=by
    ext n;simpa using congrArg (fun p:F[X]=>p.coeff n) (z (n % 2 ^ e))
  exact ⟨l a (fun t=>(k t).1),l b (fun t=>(k t).2.1),l c (fun t=>(k t).2.2.1),
    l d (fun t=>(k t).2.2.2.1),l f (fun t=>(k t).2.2.2.2.1),
    l g (fun t=>(k t).2.2.2.2.2.1),l h (fun t=>(k t).2.2.2.2.2.2.1),
    l i (fun t=>(k t).2.2.2.2.2.2.2.1),l j (fun t=>(k t).2.2.2.2.2.2.2.2)⟩
private lemma ident {e:F[X]}(w:Fin 3 -> Fin 3 -> F[X])(b:AddPoly h)(c:AddPoly l) :
    taylorAlgHom X (locG 2 2 w e p h l) =
    expand e (e * h + p) l
      (w 0 0 + w 1 0 * h + w 2 0 * h ^ 2 + w 0 1 * l + w 1 1 * h * l + w 2 1 * h ^ 2 * l + w 0 2 * l ^ 2 + w 1 2 * h * l ^ 2 + w 2 2 * h ^ 2 * l ^ 2)
      (w 1 0 + w 1 1 * l + w 1 2 * l ^ 2) (w 2 0 + w 2 1 * l + w 2 2 * l ^ 2)
      (w 0 1 + w 1 1 * h + w 2 1 * h ^ 2) (w 1 1) (w 2 1)
      (w 0 2 + w 1 2 * h + w 2 2 * h ^ 2) (w 1 2) (w 2 2):=by
  have a (v:F[X]) : taylorAlgHom X (C v) = C v:=taylor_C _ _
  simp only[locG,Nat.reduceAdd,map_sum,map_mul,map_add,map_pow,a,undo,spread _ b,spread _ c,
    Fin.sum_univ_three,Fin.val_zero,Fin.val_one,Fin.val_two,Nat.sub_zero,
    show (2:ℕ) - 1 = 1 by decide,Nat.sub_self,pow_zero,pow_one,mul_one]
  simp only[expand,here,map_add,map_mul,map_pow,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_pow,add_pow_char _ _ 2]
  ring_nf
  simp only[CharTwo.two_eq_zero,mul_zero,add_zero,zero_add]
private lemma clearGrid_G (e D:ℕ) [PerfectRing F 2] {R:Finset F}(f:Frame S (2 ^ e) D h l p)(z:Joint S R)(c k:ℕ)(big : k + 2 * c < R.card)(q:S.e.natDegree <= c)(r : p.natDegree <= c)(n:IndepG (2 ^ e) S.e (S.e * h + p) l)(w:Fin 3 -> Fin 3 -> F[X])(y : ∀ i j,(w i j).natDegree <= k)(o : (∑ i,∑ j,w i j * h ^ i.val * S.U ^ j.val * (S.e ^ (2 ^ e)) ^ (2 - j.val)) = 0) :
    ∀ i j,w i j = 0:=by
  have m:=allShift_G (2 ^ e) (locG 2 2 w S.e p h l) ((locG_deg y q r).trans_lt big)
    (fun x hx=>locG_zero e D 2 2 f o x (z _ hx))
  rw [ident w f.high f.low] at m;obtain ⟨a,b,c0,d,u,v,g,i,j⟩:=kill_G e n _ _ _ _ _ _ _ _ _ m;simp only[u,v,i,j,zero_mul,add_zero] at b c0 d g;simp only[u,v,i,j,b,c0,d,g,zero_mul,add_zero] at a;intro s t
  fin_cases s <;> fin_cases t <;> first | exact a | exact b | exact c0 | exact d | exact u | exact v | exact g | exact i | exact j
lemma uBCD [PerfectRing F 2] {R:Finset F}(f:Frame S 256 8192 h l p)(a:Joint S R)(c : h.natDegree = 8192)(i : 8192 <= S.U.natDegree)(g:S.U.natDegree <= 14975)(b:Independent S.e (S.e * h + p) l) :
    8 * R.card <= 17312 + 2 * S.U.natDegree:=by
  by_cases d:R.card <= 1044
  . omega
  have top:=f.top
  have h1:=interpG 8 8192 2 2 58 928 8 f a c (by decide) (by omega) (by omega) (by decide) (by decide) (by decide)
    (clearGrid_G 8 8192 f a 58 928 (by omega) (by omega) (by omega) b)
  omega
lemma price [PerfectRing F 2] {R:Finset F}(f:Frame S 256 8192 h l p)(d:Joint S R)(b : h.natDegree = 8192)(c : 8192 <= S.U.natDegree)(i:S.U.natDegree <= 14080)(a:Independent S.e (S.e * h + p) l) :
    3 * R.card <= 4550 + S.U.natDegree:=by
  have g:=uBCD f d b c (by omega) a;omega
lemma uBCD75 [PerfectRing F 2] {R:Finset F}(f:Frame S 256 8192 h l p)(a:Joint S R)(c : h.natDegree = 8192)(i : 8192 <= S.U.natDegree)(g:S.U.natDegree <= 14976)(b:Independent S.e (S.e * h + p) l) :
    8 * R.card <= 17312 + 2 * S.U.natDegree:=by
  by_cases d:R.card <= 1044
  . omega
  have top:=f.top
  have h1:=interpG 8 8192 2 2 58 928 8 f a c (by decide) (by omega) (by omega) (by decide) (by decide) (by decide)
    (clearGrid_G 8 8192 f a 58 928 (by omega) (by omega) (by omega) b)
  omega
lemma uBCD75_lo [PerfectRing F 2] {R:Finset F}(f:Frame S 256 8192 h l p)(a:Joint S R)(c : h.natDegree = 8192)(i : 8192 <= S.U.natDegree)(g:S.U.natDegree <= 9856)(b:Independent S.e (S.e * h + p) l) :
    4 * R.card <= 8496 + S.U.natDegree:=by
  by_cases d:R.card <= 1044
  . omega
  have top:=f.top
  have h1:=interpG 8 8192 2 2 38 608 8 f a c (by decide) (by omega) (by omega) (by decide) (by decide) (by decide)
    (clearGrid_G 8 8192 f a 38 608 (by omega) (by omega) (by omega) b)
  omega
lemma uBCD75_dyn [PerfectRing F 2] {R:Finset F}(f:Frame S 256 8192 h l p)(a:Joint S R)(g : h.natDegree = 8192)(d:Independent S.e (S.e * h + p) l) :
    128 * R.card <= 262144 + 33 * S.U.natDegree:=by
  let c:=S.U.natDegree / 256
  by_cases b:R.card <= 18 * c
  . unfold c at b;omega
  have top:=f.top
  have h1:=interpG 8 8192 2 2 c (16 * c) 8 f a g (by decide) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by omega)
    (clearGrid_G 8 8192 f a c (16 * c) (by omega) (by unfold c;omega) (by unfold c;omega) d)
  unfold c at h1;omega
lemma uBCD75_128 [PerfectRing F 2] {R:Finset F}(f:Frame S 128 16384 h l p)(a:Joint S R)(g : h.natDegree = 16384)(d:Independent128 S.e (S.e * h + p) l) :
    64 * R.card <= 262144 + 17 * S.U.natDegree:=by
  let c:=S.U.natDegree / 128
  by_cases b:R.card <= 18 * c
  . unfold c at b;omega
  have top:=f.top
  have h1:=interpG 7 16384 2 2 c (16 * c) 8 f a g (by decide) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by omega)
    (clearGrid_G 7 16384 f a c (16 * c) (by omega) (by unfold c;omega) (by unfold c;omega) d)
  unfold c at h1;omega
private abbrev U56G (q:ℕ)(e r L:F[X]) : Prop :=
  ∀ a b c d f g h i:F[X],
    a ^ q * e ^ 3 + b ^ q * r * e ^ 2 + c ^ q * r ^ 2 * e + d ^ q * r ^ 3 +
      f ^ q * L * e ^ 3 + g ^ q * L * r * e ^ 2 + h ^ q * L * r ^ 2 * e + i ^ q * L * r ^ 3 = 0 ->
    a = 0 /\ b = 0 /\ c = 0 /\ d = 0 /\ f = 0 /\ g = 0 /\ h = 0 /\ i = 0
def u56 (e r L:F[X]) : Prop :=
  ∀ a b c d f g h i:F[X],
    a ^ 256 * e ^ 3 + b ^ 256 * r * e ^ 2 + c ^ 256 * r ^ 2 * e + d ^ 256 * r ^ 3 +
      f ^ 256 * L * e ^ 3 + g ^ 256 * L * r * e ^ 2 + h ^ 256 * L * r ^ 2 * e + i ^ 256 * L * r ^ 3 = 0 ->
    a = 0 /\ b = 0 /\ c = 0 /\ d = 0 /\ f = 0 /\ g = 0 /\ h = 0 /\ i = 0
def u56_128 (e r L:F[X]) : Prop :=
  ∀ a b c d f g h i:F[X],
    a ^ 128 * e ^ 3 + b ^ 128 * r * e ^ 2 + c ^ 128 * r ^ 2 * e + d ^ 128 * r ^ 3 +
      f ^ 128 * L * e ^ 3 + g ^ 128 * L * r * e ^ 2 + h ^ 128 * L * r ^ 2 * e + i ^ 128 * L * r ^ 3 = 0 ->
    a = 0 /\ b = 0 /\ c = 0 /\ d = 0 /\ f = 0 /\ g = 0 /\ h = 0 /\ i = 0
private def uATM (e r L a b c d f g h i:F[X]) : F[X][X] :=
  C (e ^ 3) * here a + C (r * e ^ 2) * here b + C (r ^ 2 * e) * here c + C (r ^ 3) * here d +
  C (L * e ^ 3) * here f + C (L * r * e ^ 2) * here g + C (L * r ^ 2 * e) * here h + C (L * r ^ 3) * here i
private lemma kill31_G (e:ℕ) [PerfectRing F 2] {l r L:F[X]}(o:U56G (2 ^ e) l r L)(a b c d f g h i:F[X])(q : (X + C X) ^ (2 ^ e) ∣ uATM l r L a b c d f g h i) :
    a = 0 /\ b = 0 /\ c = 0 /\ d = 0 /\ f = 0 /\ g = 0 /\ h = 0 /\ i = 0:=by
  have m : (2 ^ e:ℕ) ≠ 0:=pow_ne_zero e (by decide)
  have j (t:ℕ) :
      residue (2 ^ e) t a = 0 /\ residue (2 ^ e) t b = 0 /\ residue (2 ^ e) t c = 0 /\
      residue (2 ^ e) t d = 0 /\ residue (2 ^ e) t f = 0 /\ residue (2 ^ e) t g = 0 /\
      residue (2 ^ e) t h = 0 /\ residue (2 ^ e) t i = 0:=by
    have z:=uBCS_G e t q;simp only[uATM,uAkl_G,eval_add,uBCR_G] at z;obtain ⟨a',ha⟩:=uq5_G e t a;obtain ⟨b',hb⟩:=uq5_G e t b;obtain ⟨c',hc⟩:=uq5_G e t c
    obtain ⟨d',hd⟩:=uq5_G e t d;obtain ⟨f',hf⟩:=uq5_G e t f;obtain ⟨g',hg⟩:=uq5_G e t g
    obtain ⟨h',hh⟩:=uq5_G e t h;obtain ⟨i',hi⟩:=uq5_G e t i
    rw [ha,hb,hc,hd,hf,hg,hh,hi] at z ⊢
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=o a' b' c' d' f' g' h' i' (by
      apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R:=F)));linear_combination z)
    simp [zero_pow m]
  have k (v:F[X]) (z : ∀ t,residue (2 ^ e) t v = 0) : v = 0:=by
    ext n;simpa using congrArg (fun p:F[X]=>p.coeff n) (z (n % 2 ^ e))
  exact ⟨k a (fun t=>(j t).1),k b (fun t=>(j t).2.1),k c (fun t=>(j t).2.2.1),
    k d (fun t=>(j t).2.2.2.1),k f (fun t=>(j t).2.2.2.2.1),
    k g (fun t=>(j t).2.2.2.2.2.1),k h (fun t=>(j t).2.2.2.2.2.2.1),
    k i (fun t=>(j t).2.2.2.2.2.2.2)⟩
private lemma uCN6 {e:F[X]}(w:Fin 4 -> Fin 2 -> F[X])(c:AddPoly h)(d:AddPoly l) :
    taylorAlgHom X (locG 3 1 w e p h l) =
    uATM e (e * h + p) l
      (w 0 0 + w 1 0 * h + w 2 0 * h ^ 2 + w 3 0 * h ^ 3 + w 0 1 * l + w 1 1 * h * l + w 2 1 * h ^ 2 * l + w 3 1 * h ^ 3 * l)
      (w 1 0 + w 3 0 * h ^ 2 + w 1 1 * l + w 3 1 * h ^ 2 * l)
      (w 2 0 + w 3 0 * h + w 2 1 * l + w 3 1 * h * l)
      (w 3 0 + w 3 1 * l)
      (w 0 1 + w 1 1 * h + w 2 1 * h ^ 2 + w 3 1 * h ^ 3)
      (w 1 1 + w 3 1 * h ^ 2) (w 2 1 + w 3 1 * h) (w 3 1):=by
  have b (v:F[X]) : taylorAlgHom X (C v) = C v:=taylor_C _ _
  simp only[locG,Nat.reduceAdd,map_mul,map_add,map_pow,b,undo,spread _ c,spread _ d,
    Fin.sum_univ_four,Fin.sum_univ_two,Fin.val_zero,Fin.val_one,Fin.val_two,
    show (3:Fin 4).val = 3 by rfl,Nat.sub_zero,
    show (3:ℕ) - 1 = 2 by decide,show (3:ℕ) - 2 = 1 by decide,Nat.sub_self,pow_zero,pow_one,mul_one]
  have a (x y:F[X][X]) : (x + y) ^ 3 = x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3:=by
    rw [pow_succ,add_pow_char _ _ 2];ring
  simp only[uATM,here,map_add,map_mul,map_pow,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_pow,a,add_pow_char _ _ 2]
  ring_nf
  simp only[show (3:F[X][X]) = 1 by linear_combination (CharTwo.two_eq_zero (R:=F[X][X])),
    CharTwo.two_eq_zero,mul_zero,add_zero,zero_add,mul_one]
private lemma uBdg_G (e D:ℕ) [PerfectRing F 2] {R:Finset F}(f:Frame S (2 ^ e) D h l p)(z:Joint S R)(c k:ℕ)(big : k + 3 * c < R.card)(q:S.e.natDegree <= c)(r : p.natDegree <= c)(n:U56G (2 ^ e) S.e (S.e * h + p) l)(w:Fin 4 -> Fin 2 -> F[X])(y : ∀ i j,(w i j).natDegree <= k)(o : (∑ i,∑ j,w i j * h ^ i.val * S.U ^ j.val * (S.e ^ (2 ^ e)) ^ (1 - j.val)) = 0) :
    ∀ i j,w i j = 0:=by
  have m:=allShift_G (2 ^ e) (locG 3 1 w S.e p h l) ((locG_deg y q r).trans_lt big)
    (fun x hx=>locG_zero e D 3 1 f o x (z _ hx))
  rw [uCN6 w f.high f.low] at m;obtain ⟨a,b,c0,d,u,v,g,i⟩:=kill31_G e n _ _ _ _ _ _ _ _ m;simp only[i,zero_mul,add_zero] at d v g;simp only[i,d,v,g,zero_mul,add_zero] at b c0 u;simp only[i,d,v,g,b,c0,u,zero_mul,add_zero] at a;intro s t
  fin_cases s <;> fin_cases t <;> first | exact a | exact b | exact c0 | exact d | exact u | exact v | exact g | exact i
lemma uBCA75 [PerfectRing F 2] {R:Finset F}(f:Frame S 256 8192 h l p)(a:Joint S R)(c : h.natDegree = 8192)(i : 12288 <= S.U.natDegree)(g:S.U.natDegree <= 14080)(b : u56 S.e (S.e * h + p) l) :
    7 * R.card <= 25731 + S.U.natDegree:=by
  by_cases d:R.card <= 1320
  . omega
  have top:=f.top
  have h1:=interpG 8 8192 3 1 55 1155 7 f a c (by decide) (by omega) (by omega) (by decide) (by decide) (by decide)
    (uBdg_G 8 8192 f a 55 1155 (by omega) (by omega) (by omega) b)
  omega
lemma uBCA [PerfectRing F 2] {R:Finset F}(f:Frame S 256 8192 h l p)(g:Joint S R)(b : h.natDegree = 8192)(d : 12288 <= S.U.natDegree)(c:S.U.natDegree <= 14080)(a : u56 S.e (S.e * h + p) l) :
    3 * R.card <= 4550 + S.U.natDegree:=by
  have i:=uBCA75 f g b d c a;omega
lemma uBCA75_dyn [PerfectRing F 2] {R:Finset F}(f:Frame S 256 8192 h l p)(a:Joint S R)(g : h.natDegree = 8192)(d : u56 S.e (S.e * h + p) l) :
    1792 * R.card <= 6291456 + 277 * S.U.natDegree:=by
  let c:=S.U.natDegree / 256
  by_cases b:R.card <= 24 * c
  . unfold c at b;omega
  have top:=f.top
  have h1:=interpG 8 8192 3 1 c (21 * c) 7 f a g (by decide) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by omega)
    (uBdg_G 8 8192 f a c (21 * c) (by omega) (by unfold c;omega) (by unfold c;omega) d)
  unfold c at h1;omega
lemma uBCA75_128 [PerfectRing F 2] {R:Finset F}(f:Frame S 128 16384 h l p)(a:Joint S R)(g : h.natDegree = 16384)(i:S.U.natDegree <= 32768)(d : u56_128 S.e (S.e * h + p) l) :
    896 * R.card <= 6291456 + 149 * S.U.natDegree:=by
  let c:=S.U.natDegree / 128
  by_cases b:R.card <= 24 * c
  . unfold c at b;omega
  have top:=f.top
  have h1:=interpG 7 16384 3 1 c (21 * c) 7 f a g (by decide) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by omega)
    (uBdg_G 7 16384 f a c (21 * c) (by omega) (by unfold c;omega) (by unfold c;omega) d)
  unfold c at h1;omega
private abbrev Indep34G (q:ℕ)(e r L:F[X]) : Prop :=
  ∀ a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃:F[X],
    a₀ ^ q * e ^ 2 + b₀ ^ q * r * e + c₀ ^ q * r ^ 2 +
    a₁ ^ q * L * e ^ 2 + b₁ ^ q * L * r * e + c₁ ^ q * L * r ^ 2 +
    a₂ ^ q * L ^ 2 * e ^ 2 + b₂ ^ q * L ^ 2 * r * e + c₂ ^ q * L ^ 2 * r ^ 2 +
    a₃ ^ q * L ^ 3 * e ^ 2 + b₃ ^ q * L ^ 3 * r * e + c₃ ^ q * L ^ 3 * r ^ 2 = 0 ->
    a₀ = 0 /\ b₀ = 0 /\ c₀ = 0 /\ a₁ = 0 /\ b₁ = 0 /\ c₁ = 0 /\
    a₂ = 0 /\ b₂ = 0 /\ c₂ = 0 /\ a₃ = 0 /\ b₃ = 0 /\ c₃ = 0
def Independent34 (e r L:F[X]) : Prop :=
  ∀ a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃:F[X],
    a₀ ^ 256 * e ^ 2 + b₀ ^ 256 * r * e + c₀ ^ 256 * r ^ 2 +
    a₁ ^ 256 * L * e ^ 2 + b₁ ^ 256 * L * r * e + c₁ ^ 256 * L * r ^ 2 +
    a₂ ^ 256 * L ^ 2 * e ^ 2 + b₂ ^ 256 * L ^ 2 * r * e + c₂ ^ 256 * L ^ 2 * r ^ 2 +
    a₃ ^ 256 * L ^ 3 * e ^ 2 + b₃ ^ 256 * L ^ 3 * r * e + c₃ ^ 256 * L ^ 3 * r ^ 2 = 0 ->
    a₀ = 0 /\ b₀ = 0 /\ c₀ = 0 /\ a₁ = 0 /\ b₁ = 0 /\ c₁ = 0 /\
    a₂ = 0 /\ b₂ = 0 /\ c₂ = 0 /\ a₃ = 0 /\ b₃ = 0 /\ c₃ = 0
def Independent34_128 (e r L:F[X]) : Prop :=
  ∀ a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃:F[X],
    a₀ ^ 128 * e ^ 2 + b₀ ^ 128 * r * e + c₀ ^ 128 * r ^ 2 +
    a₁ ^ 128 * L * e ^ 2 + b₁ ^ 128 * L * r * e + c₁ ^ 128 * L * r ^ 2 +
    a₂ ^ 128 * L ^ 2 * e ^ 2 + b₂ ^ 128 * L ^ 2 * r * e + c₂ ^ 128 * L ^ 2 * r ^ 2 +
    a₃ ^ 128 * L ^ 3 * e ^ 2 + b₃ ^ 128 * L ^ 3 * r * e + c₃ ^ 128 * L ^ 3 * r ^ 2 = 0 ->
    a₀ = 0 /\ b₀ = 0 /\ c₀ = 0 /\ a₁ = 0 /\ b₁ = 0 /\ c₁ = 0 /\
    a₂ = 0 /\ b₂ = 0 /\ c₂ = 0 /\ a₃ = 0 /\ b₃ = 0 /\ c₃ = 0
private def expand34 (e r L a f j b g k c h l d i m:F[X]) : F[X][X] :=
  C (e ^ 2) * here a + C (r * e) * here f + C (r ^ 2) * here j +
  C (L * e ^ 2) * here b + C (L * r * e) * here g + C (L * r ^ 2) * here k +
  C (L ^ 2 * e ^ 2) * here c + C (L ^ 2 * r * e) * here h + C (L ^ 2 * r ^ 2) * here l +
  C (L ^ 3 * e ^ 2) * here d + C (L ^ 3 * r * e) * here i + C (L ^ 3 * r ^ 2) * here m
private lemma kill34_G (e:ℕ) [PerfectRing F 2] {s r L:F[X]}(x:Indep34G (2 ^ e) s r L)(c h l d i m f j o g k q:F[X])(y : (X + C X) ^ (2 ^ e) ∣ expand34 s r L c h l d i m f j o g k q) :
    c = 0 /\ h = 0 /\ l = 0 /\ d = 0 /\ i = 0 /\ m = 0 /\
    f = 0 /\ j = 0 /\ o = 0 /\ g = 0 /\ k = 0 /\ q = 0:=by
  have w : (2 ^ e:ℕ) ≠ 0:=pow_ne_zero e (by decide)
  have a (t:ℕ) :
      residue (2 ^ e) t c = 0 /\ residue (2 ^ e) t h = 0 /\ residue (2 ^ e) t l = 0 /\
      residue (2 ^ e) t d = 0 /\ residue (2 ^ e) t i = 0 /\ residue (2 ^ e) t m = 0 /\
      residue (2 ^ e) t f = 0 /\ residue (2 ^ e) t j = 0 /\ residue (2 ^ e) t o = 0 /\
      residue (2 ^ e) t g = 0 /\ residue (2 ^ e) t k = 0 /\ residue (2 ^ e) t q = 0:=by
    have z:=uBCS_G e t y;simp only[expand34,uAkl_G,eval_add,uBCR_G] at z;obtain ⟨x0,hx0⟩:=uq5_G e t c;obtain ⟨y0,hy0⟩:=uq5_G e t h;obtain ⟨z0,hz0⟩:=uq5_G e t l
    obtain ⟨x1,hx1⟩:=uq5_G e t d;obtain ⟨y1,hy1⟩:=uq5_G e t i;obtain ⟨z1,hz1⟩:=uq5_G e t m
    obtain ⟨x2,hx2⟩:=uq5_G e t f;obtain ⟨y2,hy2⟩:=uq5_G e t j;obtain ⟨z2,hz2⟩:=uq5_G e t o
    obtain ⟨x3,hx3⟩:=uq5_G e t g;obtain ⟨y3,hy3⟩:=uq5_G e t k;obtain ⟨z3,hz3⟩:=uq5_G e t q
    rw [hx0,hy0,hz0,hx1,hy1,hz1,hx2,hy2,hz2,hx3,hy3,hz3] at z ⊢
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ :=
      x x0 y0 z0 x1 y1 z1 x2 y2 z2 x3 y3 z3 (by
        apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R:=F)));linear_combination z)
    simp [zero_pow w]
  have b (v:F[X]) (z : ∀ t,residue (2 ^ e) t v = 0) : v = 0:=by
    ext n;simpa using congrArg (fun p:F[X]=>p.coeff n) (z (n % 2 ^ e))
  exact ⟨b c (fun t=>(a t).1),b h (fun t=>(a t).2.1),
    b l (fun t=>(a t).2.2.1),b d (fun t=>(a t).2.2.2.1),
    b i (fun t=>(a t).2.2.2.2.1),b m (fun t=>(a t).2.2.2.2.2.1),
    b f (fun t=>(a t).2.2.2.2.2.2.1),b j (fun t=>(a t).2.2.2.2.2.2.2.1),
    b o (fun t=>(a t).2.2.2.2.2.2.2.2.1),b g (fun t=>(a t).2.2.2.2.2.2.2.2.2.1),
    b k (fun t=>(a t).2.2.2.2.2.2.2.2.2.2.1),b q (fun t=>(a t).2.2.2.2.2.2.2.2.2.2.2)⟩
private lemma ident34 {e:F[X]}(w:Fin 3 -> Fin 4 -> F[X])(d:AddPoly h)(f:AddPoly l) :
    taylorAlgHom X (locG 2 3 w e p h l) =
    expand34 e (e * h + p) l
      (w 0 0 + w 1 0 * h + w 2 0 * h ^ 2 +
       (w 0 1 + w 1 1 * h + w 2 1 * h ^ 2) * l +
       (w 0 2 + w 1 2 * h + w 2 2 * h ^ 2) * l ^ 2 +
       (w 0 3 + w 1 3 * h + w 2 3 * h ^ 2) * l ^ 3)
      (w 1 0 + w 1 1 * l + w 1 2 * l ^ 2 + w 1 3 * l ^ 3)
      (w 2 0 + w 2 1 * l + w 2 2 * l ^ 2 + w 2 3 * l ^ 3)
      (w 0 1 + w 1 1 * h + w 2 1 * h ^ 2 + (w 0 3 + w 1 3 * h + w 2 3 * h ^ 2) * l ^ 2)
      (w 1 1 + w 1 3 * l ^ 2)
      (w 2 1 + w 2 3 * l ^ 2)
      (w 0 2 + w 1 2 * h + w 2 2 * h ^ 2 + (w 0 3 + w 1 3 * h + w 2 3 * h ^ 2) * l)
      (w 1 2 + w 1 3 * l)
      (w 2 2 + w 2 3 * l)
      (w 0 3 + w 1 3 * h + w 2 3 * h ^ 2)
      (w 1 3)
      (w 2 3):=by
  have c (v:F[X]) : taylorAlgHom X (C v) = C v:=taylor_C _ _
  have g (a b:F[X][X]) : (a + b) ^ 3 = a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3:=by
    rw [pow_succ,add_pow_char _ _ 2];ring
  simp only[locG,Nat.reduceAdd,map_sum,map_mul,map_add,map_pow,c,undo,spread _ d,spread _ f,
    Fin.sum_univ_three,Fin.sum_univ_four,Fin.val_zero,Fin.val_one,Fin.val_two,
    show (3:Fin 4).val = 3 by decide,Nat.sub_zero,
    show (2:ℕ) - 1 = 1 by decide,Nat.sub_self,pow_zero,pow_one,mul_one,g]
  simp only[expand34,here,map_add,map_mul,map_pow,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_pow,add_pow_char _ _ 2]
  ring_nf
  simp only[CharTwo.two_eq_zero,mul_zero,add_zero,zero_add]
private lemma clearGrid34_G (e D:ℕ) [PerfectRing F 2] {R:Finset F}(f:Frame S (2 ^ e) D h l p)(o:Joint S R)(c k:ℕ)(big : k + 2 * c < R.card)(g:S.e.natDegree <= c)(m : p.natDegree <= c)(b:Indep34G (2 ^ e) S.e (S.e * h + p) l)(w:Fin 3 -> Fin 4 -> F[X])(n : ∀ i j,(w i j).natDegree <= k)(d : (∑ i,∑ j,w i j * h ^ i.val * S.U ^ j.val * (S.e ^ (2 ^ e)) ^ (3 - j.val)) = 0) :
    ∀ i j,w i j = 0:=by
  have a:=allShift_G (2 ^ e) (locG 2 3 w S.e p h l) ((locG_deg n g m).trans_lt big)
    (fun x hx=>locG_zero e D 2 3 f d x (o _ hx))
  rw [ident34 w f.high f.low] at a
  obtain ⟨a0,b0,c0,a1,b1,c1,a2,b2,c2,a3,b3,c3⟩ :=
    kill34_G e b _ _ _ _ _ _ _ _ _ _ _ _ a
  simp only[b3,c3,zero_mul,add_zero] at a3 a2 a1 a0 b2 c2 b1 c1 b0 c0;simp only[a3,zero_mul,add_zero] at a2 a1 a0;simp only[b2,c2,zero_mul,add_zero] at a2 a1 a0 b1 c1 b0 c0;simp only[a2,zero_mul,add_zero] at a1 a0;simp only[b1,c1,zero_mul,add_zero] at a1 a0 b0 c0;simp only[a1,b0,c0,zero_mul,add_zero] at a0;intro s t
  fin_cases s <;> fin_cases t <;>
    first | exact a0 | exact b0 | exact c0 | exact a1 | exact b1 | exact c1 |
            exact a2 | exact b2 | exact c2 | exact a3 | exact b3 | exact c3
lemma uBCD76_34 [PerfectRing F 2] {R:Finset F}(f:Frame S 256 8192 h l p)(a:Joint S R)(g : h.natDegree = 8192)(d:Independent34 S.e (S.e * h + p) l) :
    1408 * R.card <= 2097152 + 395 * S.U.natDegree:=by
  let c:=S.U.natDegree / 256
  by_cases b:R.card <= 24 * c
  . unfold c at b;omega
  have top:=f.top
  have h1:=interpG 8 8192 2 3 c (22 * c) 11 f a g (by decide) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by omega)
    (clearGrid34_G 8 8192 f a c (22 * c) (by omega) (by unfold c;omega) (by unfold c;omega) d)
  unfold c at h1;omega
lemma uBCD76_34_128 [PerfectRing F 2] {R:Finset F}(f:Frame S 128 16384 h l p)(a:Joint S R)(g : h.natDegree = 16384)(d:Independent34_128 S.e (S.e * h + p) l) :
    704 * R.card <= 2097152 + 203 * S.U.natDegree:=by
  let c:=S.U.natDegree / 128
  by_cases b:R.card <= 24 * c
  . unfold c at b;omega
  have top:=f.top
  have h1:=interpG 7 16384 2 3 c (22 * c) 11 f a g (by decide) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by omega)
    (clearGrid34_G 7 16384 f a c (22 * c) (by omega) (by unfold c;omega) (by unfold c;omega) d)
  unfold c at h1;omega
end
end ProximityPrize.SubmissionBinaryLower.ucG.uvA
