import ProximityPrize.SubmissionBinaryLower.P64C6Res
import ProximityPrize.SubmissionBinaryLower.P64C6Graded
set_option Elab.async false
section
section
/-!
# Flow coordinates for the trivariate challenge polynomials
The challenge stores `F[Z][X][Y]`. The flow keeps `F[X]` as the coefficient
ring and translates the other two variables around `(P(X), z)`.
-/
namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Coordinates
open Polynomial P64C6Flow P64C6Theta BCHKSSubstitutionVanish
section Shift
variable {B:Type*} [CommRing B]
noncomputable def shiftHom (u v:B):
  Polynomial (Polynomial B) →+* Polynomial (Polynomial B):=
 (Polynomial.mapRingHom (Polynomial.taylorAlgHom u).toRingHom).comp
  (Polynomial.taylorAlgHom (Polynomial.C v)).toRingHom
lemma Ev_shift (x y:PowerSeries B) (u v:B) (f:Polynomial (Polynomial B)):
  Ev x y (shiftHom u v f)=Ev (x+PowerSeries.C v) (y+PowerSeries.C u) f:=by
 induction f using Polynomial.induction_on' with
 | add p q hp hq=> simp [hp,hq]
 | monomial a p=>
   simp [shiftHom,taylor_apply,Ev_apply,eval₂_comp,eval₂_pow,eval₂_add,
    eval₂_C,eval₂_X]
lemma shift_mem {G:Grading B} {u v W:ℤ} {p:Polynomial (Polynomial B)} {x y:B}
  (hp:((G.poly u).poly v).mem W p) (hx:G.mem u x) (hy:G.mem v y):
  ((G.poly u).poly v).mem W (shiftHom x y p):=by
 apply Grading.map_mem (Polynomial.taylorAlgHom x).toRingHom
  (fun _ _ h=> Grading.taylor_mem h hx)
 exact Grading.taylor_mem hp (Grading.poly_C hy)
end Shift
section Coordinates
variable {F:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
/-- Interchange the two coefficient variables, leaving the outer `Y` variable fixed. -/
noncomputable def reorder:Tri →+* Tri:=
 Polynomial.mapRingHom Polynomial.Bivariate.swap.toRingHom
noncomputable def center (P:F[X]) (z:F):Tri →+* Tri:=
 (shiftHom (Polynomial.C z) P).comp reorder
lemma coeff_swap (p:Polynomial (Polynomial F)) (a b:ℕ):
  ((Polynomial.Bivariate.swap p).coeff b).coeff a=(p.coeff a).coeff b:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=> simp [hp,hq]
 | monomial n p=>
   induction p using Polynomial.induction_on' with
   | add p q hp hq=> simp_all
   | monomial m c=>
     rw [Polynomial.Bivariate.swap_monomial_monomial]
     simp only [coeff_monomial,Finsupp.single_apply]
     split_ifs <;> simp_all [coeff_monomial,Finsupp.single_apply]
lemma eval_swap (p:Polynomial (Polynomial F)) (z:F):
  (Polynomial.Bivariate.swap p).eval (Polynomial.C z) =
   p.map (Polynomial.evalRingHom z):=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=> simp [hp,hq]
 | monomial n p=>
   induction p using Polynomial.induction_on' with
   | add p q hp hq=> simp_all
   | monomial m c=>
     rw [Polynomial.Bivariate.swap_monomial_monomial]
     simp [← C_mul_X_pow_eq_monomial]
     ring
lemma eval_reorder (R:Tri) (P:F[X]) (z:F):
  (reorder R).eval₂ (Polynomial.evalRingHom (Polynomial.C z)) P=triEval R z P:=by
 induction R using Polynomial.induction_on' with
 | add R S hR hS=> simp [hR,hS,triEval,specializeZ]
 | monomial a p=>
   simp [reorder,eval_swap,triEval,specializeZ,coe_evalRingHom]
lemma center_coeff_zero (R:Tri) (P:F[X]) (z:F):
  (((center P z R).coeff 0).coeff 0)=triEval R z P:=by
 simp only [center,shiftHom,RingHom.comp_apply,Polynomial.coe_mapRingHom,coeff_map]
 change ((Polynomial.taylor (Polynomial.C z)
  ((Polynomial.taylor (Polynomial.C P) (reorder R)).coeff 0)).coeff 0)=_
 rw [taylor_coeff_zero,taylor_coeff_zero]
 calc
  _=(reorder R).eval₂ (Polynomial.evalRingHom (Polynomial.C z)) P:=by
    simpa only [coe_evalRingHom,eval_C] using
     (Polynomial.eval₂_at_apply (p:=reorder R)
      (Polynomial.evalRingHom (Polynomial.C z)) (Polynomial.C P)).symm
  _=_:=eval_reorder R P z
lemma center_derivative (R:Tri) (P:F[X]) (z:F):
  center P z (Polynomial.derivative R)=Polynomial.derivative (center P z R):=by
 simp [center,shiftHom,reorder,taylor_apply,derivative_map,derivative_comp]
lemma center_coeff_one (R:Tri) (P:F[X]) (z:F):
  (((center P z R).coeff 1).coeff 0)=triEval (Polynomial.derivative R) z P:=by
 rw [← center_coeff_zero,center_derivative,coeff_derivative]
 simp
noncomputable def derivativeAlong (R:Tri) (P:F[X]) (z:F):F[X]:=
 triEval (Polynomial.derivative R) z P
/-- The finite flow, expressed on the original challenge coordinates. -/
noncomputable def theta (R:Tri) (P:F[X]) (z:F) (m:ℕ):
  Tri →+* PowerSeries (F[X]):=
 (jet (center P z R) (derivativeAlong R P z) m).comp (center P z)
lemma theta_eq_curveEval (R H:Tri) (P:F[X]) (z:F) (m:ℕ):
  theta R P z m H=P64C6Res.curveEval
   (PowerSeries.C P+flow (center P z R) (derivativeAlong R P z) m)
   (Polynomial.C z) ((derivativeAlong R P z)^2) (reorder H):=by
 rw [theta,RingHom.comp_apply,center,RingHom.comp_apply,jet,RingHom.comp_apply,Ev_shift]
 simp only [P64C6Res.curveEval,parameter,add_comm]
lemma theta_self (R:Tri) (P:F[X]) (z:F) (m:ℕ) (hR:triEval R z P=0):
  (PowerSeries.X:PowerSeries (F[X]))^(m+1) ∣ theta R P z m R:=by
 rw [theta,RingHom.comp_apply]
 apply X_pow_dvd_jet_self
 ·rwa [center_coeff_zero]
 ·exact center_coeff_one R P z
lemma constantCoeff_theta (R H:Tri) (P:F[X]) (z:F) (m:ℕ):
  PowerSeries.constantCoeff (theta R P z m H)=triEval H z P:=by
 rw [theta,RingHom.comp_apply,constantCoeff_jet,center_coeff_zero]
end Coordinates
end P64C6Coordinates
end ProximityPrize.SubmissionBinaryLower
end
section
/-!
# Spatial degree bounds for the finite flow
The coefficient of order `ρ` after flow evaluation has degree at most
`W + 2ρ(w - D)`. The zero polynomial is treated separately so the bound also
has its intended meaning when an intermediate integer bound is negative.
-/
namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Degree
open Polynomial P64C6Flow P64C6Theta P64C6Coordinates
variable {F:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => P64Caps.Weighted.weightedSupportDegree
lemma natDegree_swap_coeff_le (p:Polynomial (Polynomial F)) (b:ℕ):
  ((Polynomial.Bivariate.swap p).coeff b).natDegree≤p.natDegree:=by
 apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
 intro a ha
 rw [coeff_swap,Polynomial.coeff_eq_zero_of_natDegree_lt ha,Polynomial.coeff_zero]
lemma reorder_degree (R:Tri) (D W:ℕ) (hR:wd R D≤W):
  (((degGrading F).poly 0).poly D).mem W (reorder R):=by
 intro a b
 simp only [reorder,Polynomial.coe_mapRingHom,coeff_map]
 change (degGrading F).mem ((W:ℤ) - a*D - b*0)
  (((Polynomial.Bivariate.swap (R.coeff a)).coeff b))
 rw [mul_zero,sub_zero]
 by_cases hz:(Polynomial.Bivariate.swap (R.coeff a)).coeff b=0
 ·exact Or.inl hz
 right
 have ha:R.coeff a≠0:=by
  intro h
  simp [h] at hz
 have h1:=natDegree_swap_coeff_le (R.coeff a) b
 have h2:=(P64Caps.Weighted.coeffWeight_le_of_ne R D a ha).trans hR
 have h1':(((Polynomial.Bivariate.swap (R.coeff a)).coeff b).natDegree:ℤ) ≤
   (R.coeff a).natDegree:=by exact_mod_cast h1
 have h2':((R.coeff a).natDegree:ℤ)+D*a≤W:=by exact_mod_cast h2
 nlinarith
/-- The Taylor coefficient of `V^a W^b` has spatial degree at most `W - aD`. -/
lemma center_degree (R:Tri) (P:F[X]) (z:F) (D W:ℕ)
  (hR:wd R D≤W) (hP:P.natDegree≤D) (a b:ℕ):
  (degGrading F).mem ((W:ℤ) - a*D) (((center P z R).coeff a).coeff b):=by
 have hc:(((degGrading F).poly 0).poly D).mem W (center P z R):=by
  rw [center,RingHom.comp_apply]
  apply shift_mem (reorder_degree R D W hR)
  ·exact Or.inr (by simp)
  ·exact Or.inr (by exact_mod_cast hP)
 have h:=hc a b
 simpa [Grading.poly] using h
/-- The derivative along the curve has spatial degree at most `w - D`. -/
lemma derivativeAlong_degree (R:Tri) (P:F[X]) (z:F) (D w:ℕ)
  (hR:wd R D≤w) (hP:P.natDegree≤D):
  (degGrading F).mem ((w:ℤ) - D) (derivativeAlong R P z):=by
 rw [derivativeAlong, ← center_coeff_one]
 simpa using center_degree R P z D w hR hP 1 0
/-- The complete linear degree profile of the finite flow. -/
theorem theta_degree (R H:Tri) (P:F[X]) (z:F) (D w W m:ℕ)
  (hR:wd R D≤w) (hH:wd H D≤W) (hP:P.natDegree≤D):
  Prof (degGrading F) W (2*((w:ℤ) - D)) (theta R P z m H):=by
 rw [theta,RingHom.comp_apply]
 apply prof_jet (u:=D) (v:=(w:ℤ) - D)
  (derivativeAlong_degree R P z D w hR hP)
 ·intro a b
  convert center_degree R P z D w hR hP a b using 1
  congr 1
  ring
 ·exact center_degree H P z D W hH hP
theorem coeff_theta_degree (R H:Tri) (P:F[X]) (z:F) (D w W m ρ:ℕ)
  (hR:wd R D≤w) (hH:wd H D≤W) (hP:P.natDegree≤D)
  (hne:PowerSeries.coeff ρ (theta R P z m H)≠0):
  ((PowerSeries.coeff ρ (theta R P z m H)).natDegree:ℤ) ≤
   W+2*((w:ℤ) - D)*ρ:=
 (theta_degree R H P z D w W m hR hH hP ρ).resolve_left hne
end P64C6Degree
end ProximityPrize.SubmissionBinaryLower
end
section
/-!
# From coefficient orders to the resultant count
This is the counting part of the finite flow argument. The local flatness
lemmas supply the orders used here. The bounds concern the original
trivariate representation and do not require a spatial specialization.
-/
namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Count
open Polynomial P64C6Coordinates P64C6Degree BCHKSSubstitutionVanish
variable {F:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => P64Caps.Weighted.weightedSupportDegree
lemma reorder_natDegree (R:Tri):(reorder R).natDegree=R.natDegree:=
 Polynomial.natDegree_map_eq_of_injective Polynomial.Bivariate.swap.injective R
lemma reorder_ne_zero {R:Tri} (hR:R≠0):reorder R≠0:=
 (Polynomial.map_ne_zero_iff Polynomial.Bivariate.swap.injective).mpr hR
lemma reorder_irreducible {R:Tri} (hR:Irreducible R):Irreducible (reorder R):=
 (MulEquiv.irreducible_iff
  (f:=(Polynomial.mapEquiv Polynomial.Bivariate.swap.toRingEquiv).toMulEquiv)).mpr hR
lemma reorder_coeff_degree (R:Tri) (d:ℕ)
  (hR: ∀ j a,((R.coeff j).coeff a).natDegree≤d) (j:ℕ):
  ((reorder R).coeff j).natDegree≤d:=by
 apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
 intro b hb
 ext a
 simp only [reorder,Polynomial.coe_mapRingHom,coeff_map,coeff_zero]
 change ((Polynomial.Bivariate.swap (R.coeff j)).coeff b).coeff a=0
 rw [coeff_swap]
 exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hR j a).trans_lt hb)
/-- Local multiplicities whose sum exceeds the spatial degree force a coefficient to vanish. -/
theorem coeff_theta_eq_zero_of_orders {ι:Type*} (R H:Tri) (P:F[X]) (z:F)
  (D w W m ρ:ℕ) (hR:wd R D≤w) (hH:wd H D≤W) (hP:P.natDegree≤D)
  (ω:ι ↪ F) (A:Finset ι) (orders:ι→ℕ)
  (ho: ∀ i∈A,(Polynomial.X - Polynomial.C (ω i))^orders i ∣
   PowerSeries.coeff ρ (theta R P z m H))
  (hgt:(W:ℤ)+2*((w:ℤ) - D)*ρ < ∑ i∈A,(orders i:ℤ)):
  PowerSeries.coeff ρ (theta R P z m H)=0:=by
 classical
 by_contra hne
 have hdeg:=coeff_theta_degree R H P z D w W m ρ hR hH hP hne
 have hc: ∑ i∈A,orders i≤(PowerSeries.coeff ρ (theta R P z m H)).natDegree:=by
  calc
   ∑ i∈A,orders i ≤
     ∑ i∈A,(PowerSeries.coeff ρ (theta R P z m H)).rootMultiplicity (ω i):=
    Finset.sum_le_sum fun i hi=> (Polynomial.le_rootMultiplicity_iff hne).mpr (ho i hi)
   _≤_:=P64Cofactor.sum_rootMultiplicity_le_natDegree _ ω A
 have hc': ∑ i∈A,(orders i:ℤ) ≤
   ((PowerSeries.coeff ρ (theta R P z m H)).natDegree:ℤ):=by exact_mod_cast hc
 omega
/-- Resultant orders for the original challenge coordinates. -/
theorem sum_theta_orders_le (R H:Tri) (hirr:Irreducible R)
  (hH:H≠0) (hsmall:H.natDegree < R.natDegree)
  (dR dH:ℕ) (hRdeg: ∀ j a,((R.coeff j).coeff a).natDegree≤dR)
  (hHdeg: ∀ j a,((H.coeff j).coeff a).natDegree≤dH)
  (S:Finset F) (P:F→F[X]) (r:F→ℕ) (m:ℕ)
  (hcurve: ∀ z∈S,triEval R z (P z)=0)
  (hderiv: ∀ z∈S,derivativeAlong R (P z) z≠0)
  (hr: ∀ z∈S,r z≤m+1)
  (hvan: ∀ z∈S, ∀ ρ < r z,PowerSeries.coeff ρ (theta R (P z) z m H)=0):
  ∑ z∈S,r z≤H.natDegree*dR+R.natDegree*dH:=by
 have hn: ¬ reorder R ∣ reorder H:=by
  intro hd
  have hh:=Polynomial.natDegree_le_of_dvd hd (reorder_ne_zero hH)
  rw [reorder_natDegree,reorder_natDegree] at hh
  omega
 have hpos:0 < (reorder R).natDegree:=by rw [reorder_natDegree];omega
 let zs:F ↪ F[X]:=⟨Polynomial.C,Polynomial.C_injective⟩
 let y:F→PowerSeries (F[X]):=fun z=> PowerSeries.C (P z) +
  P64C6Theta.flow (center (P z) z R) (derivativeAlong R (P z) z) m
 have hc:=P64C6Res.sum_orders_le (reorder R) (reorder H)
  (reorder_irreducible hirr) hpos hn dR dH
  (reorder_coeff_degree R dR hRdeg) (reorder_coeff_degree H dH hHdeg)
  zs S r y (fun z=> (derivativeAlong R (P z) z)^2)
  (fun z hz=> pow_ne_zero _ (hderiv z hz))
  (fun z hz=> ?_) (fun z hz=> ?_)
 ·simpa only [reorder_natDegree] using hc
 ·dsimp only [y,zs,Function.Embedding.coeFn_mk]
  rw [← theta_eq_curveEval]
  exact dvd_trans (pow_dvd_pow _ (hr z hz)) (theta_self R (P z) z m (hcurve z hz))
 ·dsimp only [y,zs,Function.Embedding.coeFn_mk]
  rw [← theta_eq_curveEval]
  exact PowerSeries.X_pow_dvd_iff.mpr (hvan z hz)
end P64C6Count
end ProximityPrize.SubmissionBinaryLower
end
section
/-!
# Comparing the flow in moving line coordinates
A line displacement is a polynomial `η(W)` with zero constant coefficient.
The finite flow is unchanged, through its truncation order, when this
displacement is absorbed into the outer coordinate. This also applies to
Frobenius-twisted lines, whose displacement is a higher power of `W`.
-/
namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Shear
open Polynomial P64C6Flow P64C6Theta
variable {B:Type*} [CommRing B]
noncomputable def shear (η:Polynomial B):
  Polynomial (Polynomial B) →+* Polynomial (Polynomial B):=
 Polynomial.compRingHom (Polynomial.X+Polynomial.C η)
lemma Ev_shear (x y:PowerSeries B) (η:Polynomial B) (f:Polynomial (Polynomial B)):
  Ev x y (shear η f)=Ev (x+η.eval₂ PowerSeries.C y) y f:=by
 simp [shear,Ev_apply,eval₂_comp,eval₂_add,eval₂_C,eval₂_X]
lemma shear_coeff_zero (η:Polynomial B) (hη:η.coeff 0=0)
  (f:Polynomial (Polynomial B)):
  ((shear η f).coeff 0).coeff 0=(f.coeff 0).coeff 0:=by
 induction f using Polynomial.induction_on' with
 | add f g hf hg=> simp [hf,hg]
 | monomial a p=>
   have hη':η.eval 0=0:=by simpa only [coeff_zero_eq_eval_zero] using hη
   simp [shear,coeff_zero_eq_eval_zero,eval_comp,hη',eval_pow,Finsupp.single_apply]
   split_ifs <;> simp [*]
lemma shear_derivative (η:Polynomial B) (f:Polynomial (Polynomial B)):
  shear η (Polynomial.derivative f)=Polynomial.derivative (shear η f):=by
 simp [shear,derivative_comp]
lemma shear_coeff_one (η:Polynomial B) (hη:η.coeff 0=0)
  (f:Polynomial (Polynomial B)):
  ((shear η f).coeff 1).coeff 0=(f.coeff 1).coeff 0:=by
 have h:=shear_coeff_zero η hη (Polynomial.derivative f)
 rw [shear_derivative,coeff_derivative,coeff_derivative] at h
 simpa using h
noncomputable def correction (η:Polynomial B) (s:B):PowerSeries B:=
 PowerSeries.C s*PowerSeries.X*η.divX.eval₂ PowerSeries.C (parameter s)
lemma constantCoeff_correction (η:Polynomial B) (s:B):
  PowerSeries.constantCoeff (correction η s)=0:=by
 simp [correction]
lemma correction_spec (η:Polynomial B) (hη:η.coeff 0=0) (s:B):
  PowerSeries.C s*correction η s=η.eval₂ PowerSeries.C (parameter s):=by
 have heq:Polynomial.X*η.divX=η:=by
  simpa [hη] using Polynomial.X_mul_divX_add η
 conv_rhs=> rw [← heq,eval₂_mul,eval₂_X]
 simp only [correction,parameter,pow_two,map_mul]
 ring
/-- Evaluation preserves congruence in its outer argument. -/
lemma Ev_sub_dvd (f:Polynomial (Polynomial B)) (y x x':PowerSeries B):
  x - x' ∣ Ev x y f - Ev x' y f:=by
 have h:=Polynomial.sub_dvd_eval_sub x x'
  (f.map (Polynomial.eval₂RingHom PowerSeries.C y))
 simpa [Polynomial.eval_map,Ev_apply] using h
lemma Ev_correction (f:Polynomial (Polynomial B)) (η:Polynomial B)
  (hη:η.coeff 0=0) (s:B) (x:PowerSeries B):
  Ev (PowerSeries.C s*(x - correction η s)) (parameter s) (shear η f) =
   Ev (PowerSeries.C s*x) (parameter s) f:=by
 rw [Ev_shear, ← correction_spec η hη s]
 rw [mul_sub,sub_add_cancel]
variable [IsDomain B]
lemma X_pow_dvd_of_C_mul {c:B} (hc:c≠0) {x:PowerSeries B} {n:ℕ}
  (h:(PowerSeries.X:PowerSeries B)^n ∣ PowerSeries.C c*x):
  (PowerSeries.X:PowerSeries B)^n ∣ x:=by
 rw [PowerSeries.X_pow_dvd_iff] at h ⊢
 intro k hk
 have heq:=h k hk
 rw [PowerSeries.coeff_C_mul] at heq
 exact (mul_eq_zero.mp heq).resolve_left hc
/-- The corrected iterate solves the shifted equation to the same order. -/
lemma corrected_residual (f:Polynomial (Polynomial B)) (η:Polynomial B)
  (hη:η.coeff 0=0) (s:B) (hs:s≠0) (m:ℕ)
  (h00:(f.coeff 0).coeff 0=0) (h10:(f.coeff 1).coeff 0=s):
  let x:=iter (red f s) m - correction η s
  (PowerSeries.X:PowerSeries B)^(m+1) ∣
   x+Ev x PowerSeries.X (red (shear η f) s):=by
 dsimp only
 apply X_pow_dvd_of_C_mul (pow_ne_zero 2 hs)
 rw [← red_spec (shear η f) s
  (by rw [shear_coeff_zero η hη,h00]) (by rw [shear_coeff_one η hη,h10])]
 change PowerSeries.X^(m+1) ∣
  Ev (PowerSeries.C s*(iter (red f s) m - correction η s)) (parameter s) (shear η f)
 rw [Ev_correction f η hη s]
 exact X_pow_dvd_jet_self f s m h00 h10
/-- Uniqueness identifies the corrected iterate with the local one. -/
lemma corrected_iter_congr (f:Polynomial (Polynomial B)) (η:Polynomial B)
  (hη:η.coeff 0=0) (s:B) (hs:s≠0) (m:ℕ)
  (h00:(f.coeff 0).coeff 0=0) (h10:(f.coeff 1).coeff 0=s):
  (PowerSeries.X:PowerSeries B)^(m+1) ∣
   (iter (red f s) m - correction η s) - iter (red (shear η f) s) m:=by
 apply eq_mod_of_residual (red (shear η f) s) (red_coeff_one_zero _ _) m
 ·simp [constantCoeff_iter _ (red_coeff_zero_zero f s),constantCoeff_correction]
 ·exact constantCoeff_iter _ (red_coeff_zero_zero _ _) m
 ·exact corrected_residual f η hη s hs m h00 h10
 ·exact iter_residual _ (red_coeff_zero_zero _ _) (red_coeff_one_zero _ _) m
theorem jet_shear_congr (f H:Polynomial (Polynomial B)) (η:Polynomial B)
  (hη:η.coeff 0=0) (s:B) (hs:s≠0) (m:ℕ)
  (h00:(f.coeff 0).coeff 0=0) (h10:(f.coeff 1).coeff 0=s):
  (PowerSeries.X:PowerSeries B)^(m+1) ∣
   jet f s m H - jet (shear η f) s m (shear η H):=by
 have hc:=dvd_mul_of_dvd_right (corrected_iter_congr f η hη s hs m h00 h10)
  (PowerSeries.C s)
 rw [mul_sub] at hc
 have he:=dvd_trans hc (Ev_sub_dvd (shear η H) (parameter s) _ _)
 rw [Ev_correction H η hη s] at he
 exact he
theorem coeff_jet_shear (f H:Polynomial (Polynomial B)) (η:Polynomial B)
  (hη:η.coeff 0=0) (s:B) (hs:s≠0) (m ρ:ℕ) (hρ:ρ≤m)
  (h00:(f.coeff 0).coeff 0=0) (h10:(f.coeff 1).coeff 0=s):
  PowerSeries.coeff ρ (jet f s m H) =
   PowerSeries.coeff ρ (jet (shear η f) s m (shear η H)):=by
 have h:=PowerSeries.X_pow_dvd_iff.mp (jet_shear_congr f H η hη s hs m h00 h10) ρ (by omega)
 simpa only [map_sub,sub_eq_zero] using h
/-- Transport a local profile back to the global flow, through its truncation order. -/
theorem jet_order_of_shear {G:Grading B} {L N:ℤ}
  (f H:Polynomial (Polynomial B)) (η:Polynomial B) (hη:η.coeff 0=0)
  (s:B) (hs:s≠0) (m ρ:ℕ) (hρ:ρ≤m)
  (h00:(f.coeff 0).coeff 0=0) (h10:(f.coeff 1).coeff 0=s)
  (hsg:G.mem L s)
  (hf: ∀ a b:ℕ,G.mem (1+L - a) (((shear η f).coeff a).coeff b))
  (hH: ∀ a b:ℕ,G.mem (N - a) (((shear η H).coeff a).coeff b)):
  G.mem (N+2*L*ρ) (PowerSeries.coeff ρ (jet f s m H)):=by
 rw [coeff_jet_shear f H η hη s hs m ρ hρ h00 h10]
 exact prof_jet (u:=1) hsg (by simpa using hf) (by simpa using hH) m ρ
end P64C6Shear
end ProximityPrize.SubmissionBinaryLower
end
section
/-!
# Local order profiles in line coordinates
After shifting a line to `U = V = 0`, substitute `U = X - x` and
`V = Δ(X) + V`. If `X - x` divides `Δ`, total order at the line becomes
a divisibility profile on the coefficients of `V`.
-/
namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Line
open Polynomial P64C6Flow P64C6Coordinates P64C6Shear
variable {F:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
/-- Substitute `z + W` in a coefficient polynomial, retaining `F[X]` as the base ring. -/
noncomputable def paramHom (z:F):F[X] →+* Polynomial (Polynomial F):=
 Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C)
  (Polynomial.X+Polynomial.C (Polynomial.C z))
noncomputable def lineExpand (x:F) (Δ:F[X]) (z:F):Tri →+* Tri:=
 Polynomial.eval₂RingHom (R:=Polynomial (Polynomial F)) (S:=Tri)
  (Polynomial.eval₂RingHom (R:=Polynomial F) (S:=Tri)
   (Polynomial.C.comp (paramHom z))
   (Polynomial.C (Polynomial.C ((Polynomial.X:F[X]) - Polynomial.C x))))
  (Polynomial.X+Polynomial.C (Polynomial.C Δ))
lemma ord_poly_nonpos (π:F[X]) (n:ℤ) (hn:n≤0) (p:Polynomial (Polynomial F)):
  ((Grading.ord π).poly 0).mem n p:=by
 intro b
 change π^(n - b*0).toNat ∣ p.coeff b
 simp [Int.toNat_eq_zero.mpr hn]
theorem lineExpand_order (S:Tri) (x z:F) (Δ:F[X]) (μ:ℕ)
  (hS: ∀ a b,a+b < μ→(S.coeff b).coeff a=0)
  (hΔ:Polynomial.X - Polynomial.C x ∣ Δ):
  (((Grading.ord (Polynomial.X - Polynomial.C x)).poly 0).poly 1).mem μ
   (lineExpand x Δ z S):=by
 let π:F[X]:=Polynomial.X - Polynomial.C x
 let G:=((Grading.ord π).poly 0).poly 1
 have hπ:(Grading.ord π).mem 1 π:=by simp [Grading.ord]
 have hΔ':(Grading.ord π).mem 1 Δ:=by simpa [Grading.ord,π] using hΔ
 apply Grading.eval₂_mem G _ S
  (G.add_mem (Grading.poly_X _ _) (Grading.poly_C (Grading.poly_C hΔ')))
 intro b
 apply Grading.eval₂_mem G _ (S.coeff b)
  (Grading.poly_C (Grading.poly_C hπ))
 intro a
 by_cases hlt:a+b < μ
 ·rw [hS a b hlt,map_zero]
  exact G.zero_mem _
 ·apply Grading.poly_C
  apply ord_poly_nonpos
  push_cast
  omega
noncomputable def displacement (y:F[X]) (z:F):Polynomial (Polynomial F):=
 paramHom z y - Polynomial.C (Polynomial.C (y.eval z))
lemma displacement_zero (y:F[X]) (z:F):(displacement y z).coeff 0=0:=by
 induction y using Polynomial.induction_on' with
 | add p q hp hq=> simp [displacement,map_add] at hp hq ⊢;linear_combination hp+hq
 | monomial a c=>
   simp [displacement,paramHom,coeff_zero_eq_eval_zero,eval₂_monomial,
    eval_pow,eval_mul]
/-- The local expansion agrees with the moving-line shear of the curve-centred polynomial. -/
lemma lineExpand_shift (R:Tri) (x z:F) (P y:F[X]):
  lineExpand x (P - Polynomial.C (y.eval z)) z (P64LineOrder.lineShift R x y) =
   shear (displacement y z) (center P z R):=by
 induction R using Polynomial.induction_on' with
 | add R S hR hS=>
   simpa [P64LineOrder.lineShift,Polynomial.Bivariate.shift,add_comp] using congrArg₂ (· + ·) hR hS
 | monomial j p=>
   induction p using Polynomial.induction_on' with
   | add p q hp hq=>
     simpa [P64LineOrder.lineShift,Polynomial.Bivariate.shift,add_comp] using congrArg₂ (· + ·) hp hq
   | monomial a p=>
     induction p using Polynomial.induction_on' with
     | add p q hp hq=>
       simpa [P64LineOrder.lineShift,Polynomial.Bivariate.shift,add_comp] using congrArg₂ (· + ·) hp hq
     | monomial b c=>
       simp [lineExpand,P64LineOrder.lineShift,Polynomial.Bivariate.shift,
        shear,center,shiftHom,reorder,paramHom,displacement,
        Polynomial.Bivariate.swap_monomial_monomial,Polynomial.taylor_apply,
        Polynomial.eval₂_pow,Polynomial.eval₂_add,
        Polynomial.eval₂_mul,Polynomial.eval₂_monomial]
       simp only [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
       ring
/-- Line order becomes the coefficient profile for the sheared, curve-centred polynomial. -/
lemma shear_center_order (R:Tri) (x z:F) (P y:F[X]) (μ:ℕ)
  (hR:P64LineOrder.OrdGE R x y μ) (hmatch:P.eval x=y.eval z) (a b:ℕ):
  (Grading.ord (Polynomial.X - Polynomial.C x)).mem ((μ:ℤ) - a)
   (((shear (displacement y z) (center P z R)).coeff a).coeff b):=by
 have hΔ:Polynomial.X - Polynomial.C x ∣ P - Polynomial.C (y.eval z):=by
  rw [Polynomial.dvd_iff_isRoot]
  simp [Polynomial.IsRoot,hmatch]
 have h:=lineExpand_order (P64LineOrder.lineShift R x y) x z
  (P - Polynomial.C (y.eval z)) μ hR hΔ
 rw [lineExpand_shift] at h
 simpa [Grading.poly] using h a b
/-- Vanishing along a line increases the order of every finite-flow coefficient. -/
theorem theta_order (R H:Tri) (x z:F) (P y:F[X]) (μ ν m ρ:ℕ)
  (hμ:1≤μ) (hρ:ρ≤m)
  (hR:P64LineOrder.OrdGE R x y μ) (hH:P64LineOrder.OrdGE H x y ν)
  (hmatch:P.eval x=y.eval z) (hcurve:BCHKSSubstitutionVanish.triEval R z P=0)
  (hs:derivativeAlong R P z≠0):
  (Polynomial.X - Polynomial.C x)^(ν+2*ρ*(μ - 1)) ∣
   PowerSeries.coeff ρ (theta R P z m H):=by
 let π:F[X]:=Polynomial.X - Polynomial.C x
 let f:=center P z R
 let η:=displacement y z
 have hη:η.coeff 0=0:=displacement_zero y z
 have h00:(f.coeff 0).coeff 0=0:=by
  rw [center_coeff_zero];exact hcurve
 have h10:(f.coeff 1).coeff 0=derivativeAlong R P z:=center_coeff_one R P z
 have hsg:(Grading.ord π).mem ((μ:ℤ) - 1) (derivativeAlong R P z):=by
  have h:=shear_center_order R x z P y μ hR hmatch 1 0
  rw [shear_coeff_one _ (displacement_zero y z),center_coeff_one] at h
  exact h
 have ho:=jet_order_of_shear (G:=Grading.ord π) (L:=(μ:ℤ) - 1) (N:=ν)
  f (center P z H) η hη (derivativeAlong R P z) hs m ρ hρ h00 h10 hsg
  (fun a b=> by
   rw [show (1:ℤ)+((μ:ℤ) - 1) - a=μ - a by ring]
   exact shear_center_order R x z P y μ hR hmatch a b)
  (shear_center_order H x z P y ν hH hmatch)
 change π^((ν:ℤ)+2*((μ:ℤ) - 1)*ρ).toNat ∣ _ at ho
 have he:((ν:ℤ)+2*((μ:ℤ) - 1)*ρ).toNat=ν+2*ρ*(μ - 1):=by
  have hi:(ν:ℤ)+2*((μ:ℤ) - 1)*ρ=(ν+2*ρ*(μ - 1):ℕ):=by
   rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hμ]
   push_cast
   ring
  rw [hi,Int.toNat_natCast]
 rw [he] at ho
 exact ho
/-- A local cofactor may be removed because the defining equation vanishes to the truncation order. -/
theorem theta_flat_order (R H G:Tri) (x z:F) (P y:F[X]) (μ ν m ρ:ℕ)
  (hμ:1≤μ) (hρ:ρ≤m)
  (hR:P64LineOrder.OrdGE R x y μ)
  (hflat:P64LineOrder.OrdGE (H+R*G) x y ν)
  (hmatch:P.eval x=y.eval z) (hcurve:BCHKSSubstitutionVanish.triEval R z P=0)
  (hs:derivativeAlong R P z≠0):
  (Polynomial.X - Polynomial.C x)^(ν+2*ρ*(μ - 1)) ∣
   PowerSeries.coeff ρ (theta R P z m H):=by
 have ho:=theta_order R (H+R*G) x z P y μ ν m ρ hμ hρ hR hflat hmatch hcurve hs
 have hmul:(PowerSeries.X:PowerSeries (F[X]))^(m+1) ∣ theta R P z m (R*G):=by
  rw [map_mul]
  exact dvd_mul_of_dvd_left (theta_self R P z m hcurve) _
 have hcoeff:=PowerSeries.X_pow_dvd_iff.mp hmul ρ (by omega)
 have hev:theta R P z m (H+R*G)=theta R P z m H+theta R P z m (R*G):=
  (theta R P z m).map_add H (R*G)
 rw [hev,map_add,hcoeff,add_zero] at ho
 exact ho
end P64C6Line
end ProximityPrize.SubmissionBinaryLower
end
section
/-!
# The finite Stepanov implication for a flat auxiliary polynomial
Once a nonzero auxiliary polynomial of outer degree below that of `R` is
available, line flatness forces parameter orders in its resultant with `R`.
The dimension count that constructs the auxiliary is separate.
-/
namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Step
open Polynomial P64C6Coordinates P64C6Count P64C6Line BCHKSSubstitutionVanish
variable {F ι:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => P64Caps.Weighted.weightedSupportDegree
lemma forcing_inequality (A:Finset ι) (ν μ:ι→ℕ) (W w D ρ:ℕ)
  (hb:2*(ρ:ℤ)*((w:ℤ) - D - ∑ i∈A,((μ i - 1:ℕ):ℤ)) <
   (∑ i∈A,(ν i:ℤ)) - W):
  (W:ℤ)+2*((w:ℤ) - D)*ρ <
   ∑ i∈A,((ν i+2*ρ*(μ i - 1):ℕ):ℤ):=by
 simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Finset.sum_add_distrib,
  ← Finset.mul_sum]
 nlinarith
/-- A flat auxiliary polynomial bounds the total order of all selected bad parameters. -/
theorem sum_forced_orders_le (R H:Tri) (hirr:Irreducible R)
  (hH:H≠0) (hsmall:H.natDegree < R.natDegree)
  (D w W dR e m:ℕ) (hRw:wd R D≤w) (hHw:wd H D≤W)
  (hRdeg: ∀ j a,((R.coeff j).coeff a).natDegree≤dR)
  (hHdeg: ∀ j a,((H.coeff j).coeff a).natDegree≤e)
  (ω:ι ↪ F) (y:ι→F[X]) (μ ν:ι→ℕ) (G:ι→Tri)
  (S:Finset F) (P:F→F[X]) (A:F→Finset ι) (r:F→ℕ)
  (hP: ∀ z∈S,(P z).natDegree≤D)
  (hcurve: ∀ z∈S,triEval R z (P z)=0)
  (hderiv: ∀ z∈S,derivativeAlong R (P z) z≠0)
  (hr: ∀ z∈S,r z≤m+1)
  (hμ: ∀ z∈S, ∀ i∈A z,1≤μ i)
  (hRord: ∀ z∈S, ∀ i∈A z,P64LineOrder.OrdGE R (ω i) (y i) (μ i))
  (hflat: ∀ z∈S, ∀ i∈A z,P64LineOrder.OrdGE (H+R*G i) (ω i) (y i) (ν i))
  (hmatch: ∀ z∈S, ∀ i∈A z,(P z).eval (ω i)=(y i).eval z)
  (hb: ∀ z∈S, ∀ ρ < r z,
   2*(ρ:ℤ)*((w:ℤ) - D - ∑ i∈A z,((μ i - 1:ℕ):ℤ)) <
    (∑ i∈A z,(ν i:ℤ)) - W):
  ∑ z∈S,r z≤H.natDegree*dR+R.natDegree*e:=by
 apply sum_theta_orders_le R H hirr hH hsmall dR e hRdeg hHdeg S P r m hcurve hderiv hr
 intro z hz ρ hρ
 have hρm:ρ≤m:=by have:=hr z hz;omega
 apply coeff_theta_eq_zero_of_orders R H (P z) z D w W m ρ hRw hHw (hP z hz)
  ω (A z) (fun i=> ν i+2*ρ*(μ i - 1))
 ·intro i hi
  exact theta_flat_order R H (G i) (ω i) z (P z) (y i) (μ i) (ν i) m ρ
   (hμ z hz i hi) hρm (hRord z hz i hi) (hflat z hz i hi)
   (hmatch z hz i hi) (hcurve z hz) (hderiv z hz)
 ·exact forcing_inequality (A z) ν μ W w D ρ (hb z hz ρ hρ)
end P64C6Step
end ProximityPrize.SubmissionBinaryLower
end
end
section
section
/-!
# The flat auxiliary kernel and uniqueness of its local cofactors
The unknowns are the global auxiliary coefficients and one bounded cofactor
per line. Cofactor uniqueness makes every nonzero kernel vector have a
nonzero global auxiliary component.
-/
namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Flat
open Polynomial P64Found P64LineOrder Module
variable {F:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
noncomputable def lineShiftLM (x:F) (y:F[X]):Tri →ₗ[F] Tri where
 toFun R:=lineShift R x y
 map_add' R H:=by simp [lineShift,Polynomial.Bivariate.shift]
 map_smul' a R:=by simp [lineShift,Polynomial.Bivariate.shift,Algebra.smul_def]
section Kernel
variable {ι:Type*} [Fintype ι]
noncomputable def constraints (R:Tri) (B:Finset (ℕ × ℕ × ℕ))
  (C T:ι→Finset (ℕ × ℕ × ℕ)) (x:ι→F) (y:ι→F[X]):
  ((B→F) × (∀ i,C i→F)) →ₗ[F] (∀ i,T i→F):=
 LinearMap.pi fun i=>
  let first:((B→F) × (∀ i,C i→F)) →ₗ[F] Tri:=
   (lineShiftLM (x i) (y i)).comp
    ((comb3 B).comp (LinearMap.fst F (B→F) (∀ i,C i→F)))
  let second:((B→F) × (∀ i,C i→F)) →ₗ[F] Tri:=
   (LinearMap.mulLeft F (lineShift R (x i) (y i))).comp
    ((comb3 (C i)).comp
     ((LinearMap.proj i:(∀ i,C i→F) →ₗ[F] (C i→F)).comp
      (LinearMap.snd F (B→F) (∀ i,C i→F))))
  (extr3 (T i)).comp
   ((first+second):((B→F) × (∀ i,C i→F)) →ₗ[F] Tri)
/-- More unknowns than equations, together with cofactor uniqueness, gives a nonzero auxiliary. -/
theorem exists_flat_coefficients (R:Tri) (B:Finset (ℕ × ℕ × ℕ))
  (C T:ι→Finset (ℕ × ℕ × ℕ)) (x:ι→F) (y:ι→F[X])
  (hcard:(∑ i,(T i).card) < B.card + ∑ i,(C i).card)
  (huniq: ∀ i (c:C i→F),
   extr3 (T i) (lineShift R (x i) (y i)*comb3 (C i) c)=0→c=0):
  ∃ (c:B→F) (g: ∀ i,C i→F),c≠0 ∧
   ∀ i,extr3 (T i) (lineShift (comb3 B c) (x i) (y i) +
    lineShift R (x i) (y i)*comb3 (C i) (g i))=0:=by
 classical
 have hdim:finrank F (∀ i,T i→F) < finrank F ((B→F) × (∀ i,C i→F)):=by
  simpa [Module.finrank_prod,Module.finrank_pi_fintype] using hcard
 have hk:=LinearMap.ker_ne_bot_of_finrank_lt
  (f:=constraints R B C T x y) hdim
 obtain ⟨v,hv,hv0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hk
 change constraints R B C T x y v=0 at hv
 have hvi: ∀ i,extr3 (T i) (lineShift (comb3 B v.1) (x i) (y i) +
   lineShift R (x i) (y i)*comb3 (C i) (v.2 i))=0:=
  fun i=> congrFun hv i
 refine ⟨v.1,v.2, ?_,hvi⟩
 intro hzero
 have hg:v.2=0:=by
  funext i
  apply huniq i
  have hi:=hvi i
  rw [hzero,map_zero,show lineShift 0 (x i) (y i)=0 by
   simp [lineShift,Polynomial.Bivariate.shift],zero_add] at hi
  exact hi
 exact hv0 (Prod.ext hzero hg)
end Kernel
/-- A supported cofactor cannot disappear in the truncated product constraints. -/
theorem cofactor_unique (S:Tri) (hS:S≠0) (s q d g:ℕ)
  (hSw:WtLE 0 q 1 d S) (C T:Finset (ℕ × ℕ × ℕ))
  (hCo: ∀ p∈C,p.1+p.2.1 < s - tord S)
  (hCw: ∀ p∈C,q*p.2.1+p.2.2≤g)
  (hT: ∀ a b l,a+b < s→q*b+l≤d+g→(a,b,l)∈T)
  (c:C→F) (hc:extr3 T (S*comb3 C c)=0):c=0:=by
 classical
 let G:=comb3 C c
 have hGmem:G∈supp C:=comb3_mem_supp C c
 by_cases hG:G=0
 ·apply comb3_injective C
  simpa [G] using hG
 have hGw:WtLE 0 q 1 g G:=by
  intro a b l hn
  have hp:(a,b,l)∈C:=by
   by_contra hnot
   exact hn (hGmem a b l hnot)
  simpa using hCw _ hp
 have hSGw:=hSw.mul hGw
 have hSG:S*G≠0:=mul_ne_zero hS hG
 have ho:s≤tord (S*G):=by
  apply (le_tord_iff hSG).mpr
  intro a b hab
  ext l
  change c3 (S*G) a b l=0
  by_cases hp:(a,b,l)∈T
  ·exact congrFun hc ⟨(a,b,l),hp⟩
  ·by_contra hn
   apply hp
   apply hT a b l hab
   simpa using hSGw a b l hn
 rw [tord_mul hS hG] at ho
 have hGo:=(le_tord_iff hG).mp (show s - tord S≤tord G by omega)
 funext p
 have hpair:=hGo p.1.1 p.1.2.1 (hCo p.1 p.2)
 have hentry:=c3_comb3 C c p.1.1 p.1.2.1 p.1.2.2
 rw [dite_eq_left p.2] at hentry
 have hz:c3 G p.1.1 p.1.2.1 p.1.2.2=0:=by simp [c3,hpair]
 exact hentry.symm.trans hz
end P64C6Flat
end ProximityPrize.SubmissionBinaryLower
end
section
/-!
# Finite coefficient boxes for flat interpolation
Exponent triples are `(a,b,l)` for `X^a Y^b Z^l`. The parameter `q` is the
weight of `Y` in the `(Y,Z)` cap, including the Frobenius-twisted case.
-/
namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Boxes
private def tag (b:ℕ):ℕ × ℕ ↪ ℕ × ℕ × ℕ where
 toFun p:=(p.1,b,p.2)
 inj' p r h:=Prod.ext
  (congrArg (fun t:ℕ × ℕ × ℕ=> t.1) h)
  (congrArg (fun t:ℕ × ℕ × ℕ=> t.2.2) h)
def slice (b A L:ℕ):Finset (ℕ × ℕ × ℕ):=
 (Finset.range A ×ˢ Finset.range L).map (tag b)
lemma mem_slice (b A L a b' l:ℕ):
  (a,b',l)∈slice b A L↔b'=b∧a < A∧l < L:=by
 simp only [slice,Finset.mem_map,Finset.mem_product,Finset.mem_range]
 constructor
 ·rintro ⟨⟨a',l'⟩,⟨ha,hl⟩,he⟩
  have h:=Prod.mk.inj he
  have h':=Prod.mk.inj h.2
  exact ⟨h'.1.symm,h.1 ▸ ha,h'.2 ▸ hl⟩
 ·rintro ⟨rfl,ha,hl⟩
  exact ⟨(a,l),⟨ha,hl⟩,rfl⟩
lemma card_slice (b A L:ℕ):(slice b A L).card=A*L:=by
 simp [slice]
def box (h:ℕ) (A L:ℕ→ℕ):Finset (ℕ × ℕ × ℕ):=
 (Finset.range h).biUnion fun b=> slice b (A b) (L b)
lemma mem_box (h:ℕ) (A L:ℕ→ℕ) (a b l:ℕ):
  (a,b,l)∈box h A L↔b < h∧a < A b∧l < L b:=by
 simp only [box,Finset.mem_biUnion,Finset.mem_range,mem_slice]
 constructor
 ·rintro ⟨b',hb,he,ha,hl⟩
  subst b'
  exact ⟨hb,ha,hl⟩
 ·rintro ⟨hb,ha,hl⟩
  exact ⟨b,hb,rfl,ha,hl⟩
theorem card_box (h:ℕ) (A L:ℕ→ℕ):
  (box h A L).card = ∑ b∈Finset.range h,A b*L b:=by
 rw [box,Finset.card_biUnion]
 ·exact Finset.sum_congr rfl fun b _=> card_slice b (A b) (L b)
 ·intro b _ b' _ hne
  apply Finset.disjoint_left.mpr
  rintro ⟨a,c,l⟩ h1 h2
  have he1:=(mem_slice b (A b) (L b) a c l).mp h1
  have he2:=(mem_slice b' (A b') (L b') a c l).mp h2
  exact hne (he1.1.symm.trans he2.1)
/-- Global auxiliary: outer degree `< h`, spatial weight `≤ W`, parameter weight `≤ e`. -/
def auxiliary (D W q e h:ℕ):Finset (ℕ × ℕ × ℕ):=
 box h (fun b=> W+1 - D*b) (fun b=> e+1 - q*b)
lemma mem_auxiliary (D W q e h a b l:ℕ):
  (a,b,l)∈auxiliary D W q e h ↔
   b < h∧a+D*b≤W∧q*b+l≤e:=by
 rw [auxiliary,mem_box]
 omega
theorem card_auxiliary (D W q e h:ℕ):
  (auxiliary D W q e h).card =
   ∑ b∈Finset.range h,(W+1 - D*b)*(e+1 - q*b):=card_box _ _ _
/-- Line equations: total normal order `< s`, parameter weight `≤ e`. -/
def conditions (s q e:ℕ):Finset (ℕ × ℕ × ℕ):=
 box s (fun b=> s - b) (fun b=> e+1 - q*b)
lemma mem_conditions (s q e a b l:ℕ):
  (a,b,l)∈conditions s q e↔a+b < s∧q*b+l≤e:=by
 rw [conditions,mem_box]
 omega
theorem card_conditions (s q e:ℕ):
  (conditions s q e).card = ∑ b∈Finset.range s,(s - b)*(e+1 - q*b):=
 card_box _ _ _
/-- A rectangle inside the auxiliary box gives its leading quadratic lower bound. -/
theorem auxiliary_lower (D W q e h:ℕ):
  h*(W - h*D)*(e - q*h)≤(auxiliary D W q e h).card:=by
 rw [card_auxiliary]
 calc
  h*(W - h*D)*(e - q*h) =
    ∑ b∈Finset.range h,(W - h*D)*(e - q*h):=by simp [Nat.mul_assoc]
  _≤_:=by
   apply Finset.sum_le_sum
   intro b hb
   have hbh:b≤h:=Nat.le_of_lt (Finset.mem_range.mp hb)
   have hD:=Nat.mul_le_mul_left D hbh
   have hq:=Nat.mul_le_mul_left q hbh
   apply Nat.mul_le_mul
   ·rw [Nat.mul_comm h D]
    omega
   ·omega
end P64C6Boxes
end ProximityPrize.SubmissionBinaryLower
end
section
/-!
# Support and line-shift bounds for the flat interpolation boxes
-/
namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Weights
open Polynomial P64Found P64C6Flow P64C6Coordinates P64C6Boxes
variable {F:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
lemma weight_of_supp {T:Finset (ℕ × ℕ × ℕ)} {R:Tri} {α β γ k:ℕ}
  (hR:R∈supp T) (hT: ∀ p∈T,α*p.1+β*p.2.1+γ*p.2.2≤k):
  WtLE α β γ k R:=by
 intro a b l hn
 apply hT (a,b,l)
 by_contra ht
 exact hn (hR a b l ht)
lemma weight_add {R H:Tri} {α β γ k:ℕ}
  (hR:WtLE α β γ k R) (hH:WtLE α β γ k H):WtLE α β γ k (R+H):=by
 intro a b l hn
 by_cases hr:c3 R a b l=0
 ·apply hH a b l
  simpa [c3_add,hr] using hn
 ·exact hR a b l hr
lemma parameter_weight_iff (R:Tri) (q e:ℕ):
  WtLE 0 q 1 e R↔(((degGrading F).poly 0).poly q).mem e R:=by
 constructor
 ·intro h b a
  by_cases hz:(R.coeff b).coeff a=0
  ·exact Or.inl hz
  right
  have hl:c3 R a b ((R.coeff b).coeff a).natDegree≠0:=by
   simpa [c3] using Polynomial.leadingCoeff_ne_zero.mpr hz
  have hb:=h a b _ hl
  have hbi:(q:ℤ)*b+((R.coeff b).coeff a).natDegree≤e:=by
   exact_mod_cast (by simpa using hb:q*b+((R.coeff b).coeff a).natDegree≤e)
  change (((R.coeff b).coeff a).natDegree:ℤ)≤(e:ℤ) - b*q - a*0
  nlinarith
 ·intro h a b l hn
  have hz:(R.coeff b).coeff a≠0:=by
   intro hz
   simp [c3,hz] at hn
  have hb:=(h b a).resolve_left hz
  have hl:l≤((R.coeff b).coeff a).natDegree:=Polynomial.le_natDegree_of_ne_zero hn
  have hli:(l:ℤ)≤((R.coeff b).coeff a).natDegree:=by exact_mod_cast hl
  have he:(q:ℤ)*b+l≤e:=by
   change (((R.coeff b).coeff a).natDegree:ℤ)≤(e:ℤ) - b*q - a*0 at hb
   nlinarith
  simpa using (show q*b+l≤e by exact_mod_cast he)
/-- A line with parameter degree at most `q` preserves the weighted parameter cap. -/
lemma lineShift_weight (R:Tri) (x:F) (y:F[X]) (q e:ℕ)
  (hR:WtLE 0 q 1 e R) (hy:y.natDegree≤q):
  WtLE 0 q 1 e (P64LineOrder.lineShift R x y):=by
 apply (parameter_weight_iff _ q e).mpr
 change (((degGrading F).poly 0).poly q).mem e (shiftHom (Polynomial.C x) y R)
 apply shift_mem ((parameter_weight_iff R q e).mp hR)
 ·exact Or.inr (by simp)
 ·exact Or.inr (by exact_mod_cast hy)
lemma spatial_weight (R:Tri) (D W:ℕ) (hR:WtLE 1 D 0 W R):
  P64Caps.Weighted.weightedSupportDegree R D≤W:=by
 classical
 unfold P64Caps.Weighted.weightedSupportDegree
 apply Finset.sup_le
 intro b hb
 have hb0:R.coeff b≠0:=Polynomial.mem_support_iff.mp hb
 have ha0:(R.coeff b).coeff (R.coeff b).natDegree≠0:=by
  simpa using Polynomial.leadingCoeff_ne_zero.mpr hb0
 obtain ⟨l,hl⟩:=Polynomial.nonempty_support_iff.mpr ha0
 have h:=hR (R.coeff b).natDegree b l (Polynomial.mem_support_iff.mp hl)
 simpa using h
lemma outer_degree_of_supp {T:Finset (ℕ × ℕ × ℕ)} {R:Tri} {h:ℕ}
  (hne:R≠0) (hR:R∈supp T) (hT: ∀ p∈T,p.2.1 < h):R.natDegree < h:=by
 have hb0:R.coeff R.natDegree≠0:=by simpa using Polynomial.leadingCoeff_ne_zero.mpr hne
 obtain ⟨a,ha⟩:=Polynomial.nonempty_support_iff.mpr hb0
 obtain ⟨l,hl⟩:=Polynomial.nonempty_support_iff.mpr (Polynomial.mem_support_iff.mp ha)
 apply hT (a,R.natDegree,l)
 by_contra ht
 exact (Polynomial.mem_support_iff.mp hl) (hR a R.natDegree l ht)
lemma auxiliary_caps {R:Tri} (D W q e h:ℕ) (hne:R≠0)
  (hR:R∈supp (auxiliary D W q e h)):
  P64Caps.Weighted.weightedSupportDegree R D≤W∧R.natDegree < h∧WtLE 0 q 1 e R:=by
 refine ⟨spatial_weight R D W (weight_of_supp hR ?_),outer_degree_of_supp hne hR ?_,
  weight_of_supp hR ?_⟩
 ·rintro ⟨a,b,l⟩ hp
  simpa using ((mem_auxiliary D W q e h a b l).mp hp).2.1
 ·rintro ⟨a,b,l⟩ hp
  exact ((mem_auxiliary D W q e h a b l).mp hp).1
 ·rintro ⟨a,b,l⟩ hp
  simpa using ((mem_auxiliary D W q e h a b l).mp hp).2.2
/-- All coefficients of normal order below `s` are among the selected constraints. -/
lemma order_of_constraints (R:Tri) (s q e:ℕ) (hR:WtLE 0 q 1 e R)
  (hc:extr3 (conditions s q e) R=0):
  ∀ a b,a+b < s→(R.coeff b).coeff a=0:=by
 intro a b hab
 ext l
 change c3 R a b l=0
 by_contra hn
 have hwt:=hR a b l hn
 have hp:(a,b,l)∈conditions s q e:=
  (mem_conditions s q e a b l).mpr ⟨hab,by simpa using hwt⟩
 exact hn (congrFun hc ⟨(a,b,l),hp⟩)
section Inverse
variable {B:Type*} [CommRing B]
lemma shiftHom_inverse (u v:B) (R:Polynomial (Polynomial B)):
  shiftHom u v (shiftHom (-u) (-v) R)=R:=by
 have hh:(shiftHom u v).comp (shiftHom (-u) (-v))=RingHom.id _:=by
  apply Polynomial.ringHom_ext
  ·intro p
   simp [shiftHom,Polynomial.taylor_taylor]
  ·simp [shiftHom,Polynomial.taylor_apply]
 exact RingHom.congr_fun hh R
end Inverse
end P64C6Weights
end ProximityPrize.SubmissionBinaryLower
end
end
section
section
/-!
# Coefficient boxes in the bounded-pole rank comparison
-/
namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7Boxes
open P64C6Boxes P64Found
def inputBox (s h q e:ℕ):Finset (ℕ × ℕ × ℕ):=
 box h (fun _=> s) (fun b=> e+1 - q*b)
def broadBox (s h q e:ℕ):Finset (ℕ × ℕ × ℕ):=inputBox s (h+s) q (e+q*s)
def multiplesBox (s q d e:ℕ):Finset (ℕ × ℕ × ℕ):=
 box s (fun _=> s) (fun b=> e+q*s+1 - (d+q*b))
lemma mem_input (s h q e a b l:ℕ):
  (a,b,l)∈inputBox s h q e↔a < s∧b < h∧q*b+l≤e:=by
 rw [inputBox,mem_box]
 omega
lemma mem_broad (s h q e a b l:ℕ):
  (a,b,l)∈broadBox s h q e↔a < s∧b < h+s∧q*b+l≤e+q*s:=
 mem_input s (h+s) q (e+q*s) a b l
lemma mem_multiples (s q d e a b l:ℕ):
  (a,b,l)∈multiplesBox s q d e↔a < s∧b < s∧d+q*b+l≤e+q*s:=by
 rw [multiplesBox,mem_box]
 omega
lemma card_input (s h q e:ℕ):
  (inputBox s h q e).card = ∑ b∈Finset.range h,s*(e+1 - q*b):=card_box _ _ _
private def liftTag (p:ℕ × ℕ):ℕ ↪ ℕ × ℕ × ℕ where
 toFun l:=(p.1,p.2,l)
 inj' _ _ he:=congrArg (fun t:ℕ × ℕ × ℕ=> t.2.2) he
def liftSlice (p:ℕ × ℕ) (L:ℕ):Finset (ℕ × ℕ × ℕ):=(Finset.range L).map (liftTag p)
def lifted (Λ:Finset (ℕ × ℕ)) (q E:ℕ):Finset (ℕ × ℕ × ℕ):=
 Λ.biUnion fun p=> liftSlice p (E+1 - q*p.2)
variable {F:Type*} [Field F]
end P64C7Boxes
end ProximityPrize.SubmissionBinaryLower
end
section
/-!
# Lifting independent monomials from the fraction field
The WS/HS basis is chosen over `F(Z)`. Its independence implies that the
bounded `F[Z]`-span of the same monomials meets `(U^s,V^s,S)` only at zero.
-/
namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7Lift
open Polynomial P64Found P64C7 P64C7Boxes
variable {F:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "Frac" => FractionRing (Polynomial F)
end P64C7Lift
end ProximityPrize.SubmissionBinaryLower
end
end
section
/-!
# The dimension contribution of multiples of the local equation
-/
namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7Multiples
open Polynomial P64Found P64C7Boxes P64C7Truncation Module
variable {F:Type*} [Field F]
noncomputable local instance:CommRing (Polynomial F):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial F)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial (Polynomial F))):=AddMonoidAlgebra.commRing
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
lemma product_covered (S G:Tri) (s h q d e:ℕ) (hY:S.natDegree≤h)
  (hW:WtLE 0 q 1 d S) (hG:G∈supp (multiplesBox s q d e))
  (a b l:ℕ) (ha:a < s) (hne:c3 (S*G) a b l≠0):
  (a,b,l)∈broadBox s h q e:=by
 classical
 by_contra hnot
 apply hne
 rw [c3_mul]
 refine Finset.sum_eq_zero fun bb hbb=> Finset.sum_eq_zero fun aa haa=>
  Finset.sum_eq_zero fun ll hll=> ?_
 by_cases hs:c3 S aa.1 bb.1 ll.1=0
 ·simp [hs]
 by_cases hg:c3 G aa.2 bb.2 ll.2=0
 ·simp [hg]
 have hSb:S.coeff bb.1≠0:=by
  intro hz
  simp [c3,hz] at hs
 have hb1:bb.1≤h:=(Polynomial.le_natDegree_of_ne_zero hSb).trans hY
 have hp:(aa.2,bb.2,ll.2)∈multiplesBox s q d e:=by
  by_contra hp
  exact hg (hG aa.2 bb.2 ll.2 hp)
 have hM:=(mem_multiples s q d e aa.2 bb.2 ll.2).mp hp
 have hS:=hW aa.1 bb.1 ll.1 hs
 have hb:=Finset.HasAntidiagonal.mem_antidiagonal.mp hbb
 have hl:=Finset.HasAntidiagonal.mem_antidiagonal.mp hll
 have ht:(a,b,l)∈broadBox s h q e:=by
  apply (mem_broad s h q e a b l).mpr
  refine ⟨ha,by omega, ?_⟩
  rw [← hb, ← hl]
  nlinarith only [hS,hM.2.2]
 exact False.elim (hnot ht)
noncomputable def quotientMap (s:ℕ) (S:Tri) (BT:Finset (ℕ × ℕ × ℕ)):
  supp (F:=F) BT →ₗ[F] (Tri ⧸ residualIdeal s S):=
 (Ideal.Quotient.mkₐ F (residualIdeal s S)).toLinearMap.domRestrict (supp BT)
end P64C7Multiples
end ProximityPrize.SubmissionBinaryLower
end
section
section
/-!
# The bounded-pole count in rank form
The image of `V^s` times the input box and the independent lifted monomials
form disjoint subspaces of the broad-box image. Truncated multiples of `S`
provide the complementary lower bound on its kernel.
-/
namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7Rank
open Polynomial P64Found P64C7 P64C7Boxes P64C7Truncation P64C7Multiples P64C7Lift Module
variable {F:Type*} [Field F]
noncomputable local instance:CommRing (Polynomial F):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial F)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial (Polynomial F))):=AddMonoidAlgebra.commRing
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
lemma Vpow_support (G:Tri) (s h q e:ℕ) (hG:G∈supp (inputBox s h q e)):
  (Polynomial.X:Tri)^s*G∈supp (broadBox s h q e):=by
 intro a b l hnot
 unfold c3
 rw [Polynomial.coeff_X_pow_mul']
 split_ifs with hb
 ·apply hG a (b - s) l
  intro hp
  have hm:=(mem_input s h q e a (b - s) l).mp hp
  apply hnot
  apply (mem_broad s h q e a b l).mpr
  refine ⟨hm.1,by omega, ?_⟩
  have heq:q*b=q*(b - s)+q*s:=by
   rw [← Nat.mul_add,Nat.sub_add_cancel hb]
  omega
 ·simp
noncomputable def phi (S:Tri) (s h q e:ℕ):
  supp (F:=F) (inputBox s h q e) →ₗ[F] (Tri ⧸ residualIdeal s S):=
 (Ideal.Quotient.mkₐ F (residualIdeal s S)).toLinearMap.comp
  ((LinearMap.mulLeft F ((Polynomial.X:Tri)^s)).comp (supp (inputBox s h q e)).subtype)
end P64C7Rank
end ProximityPrize.SubmissionBinaryLower
end
section
/-!
# A polynomial upper bound for the bounded-pole rank
The leading terms are `s(h-mu)e + (d-q*mu)s²`. The lower-order terms are
bounded without evaluating a coefficient box or dividing a large sum.
-/
namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7Counts
open P64Found P64C7 P64C7Boxes P64C7Rank Module
lemma input_upper (s h q e:ℕ):(inputBox s h q e).card≤s*h*(e+1):=by
 rw [card_input]
 calc
  _ ≤ ∑ _∈Finset.range h,s*(e+1):=
    Finset.sum_le_sum fun _ _=> Nat.mul_le_mul_left s (Nat.sub_le _ _)
  _=_:=by simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
variable {F:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
end P64C7Counts
end ProximityPrize.SubmissionBinaryLower
end
section
/-!
# A global auxiliary from the residual rank bound
The coefficient restriction maps a globally bounded polynomial to its local
box. A nonzero kernel element gives residual divisibility in the original
line coordinates.
-/
namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7Auxiliary
open Polynomial P64Found P64LineOrder P64C6Coordinates P64C6Weights P64C6Boxes
 P64C7Truncation P64C7Boxes P64C7Rank Module
variable {F:Type*} [Field F]
noncomputable local instance:CommRing (Polynomial F):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial F)):=AddMonoidAlgebra.commRing
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
noncomputable def xLine (x:F):Tri:=
 Polynomial.C (Polynomial.X - Polynomial.C (Polynomial.C x))
noncomputable def yLine (y:F[X]):Tri:=
 Polynomial.X - Polynomial.C (Polynomial.C y)
def Residual (R H:Tri) (x:F) (y:F[X]) (s:ℕ):Prop:=
 ∃ A B:Tri,yLine y^s*H=xLine x^s*A+R*B
lemma lineShift_degree_le (R:Tri) (x:F) (y:F[X]):
  (lineShift R x y).natDegree≤R.natDegree:=by
 change (Polynomial.map _ (Polynomial.taylor _ R)).natDegree≤R.natDegree
 exact Polynomial.natDegree_map_le.trans_eq (Polynomial.natDegree_taylor R _)
noncomputable def restriction (x:F) (y:F[X]) (D W q e h s:ℕ):
  supp (F:=F) (auxiliary D W q e h) →ₗ[F] supp (F:=F) (inputBox s h q e):=
 LinearMap.codRestrict (supp (inputBox s h q e))
  ((cut (inputBox s h q e)).comp
   ((P64C6Flat.lineShiftLM x y).comp (supp (auxiliary D W q e h)).subtype))
  (fun H=> cut_mem _ _)
lemma shift_covered (x:F) (y:F[X]) (D W q e h s:ℕ)
  (hy:y.natDegree≤q) (H:Tri) (hH:H∈supp (auxiliary D W q e h)):
  ∀ a b l,a < s→c3 (lineShift H x y) a b l≠0 →
   (a,b,l)∈inputBox s h q e:=by
 intro a b l ha hn
 have hne:H≠0:=by
  intro hz
  simp [hz,lineShift,Polynomial.Bivariate.shift,c3] at hn
 have hc:=auxiliary_caps D W q e h hne hH
 have hw:=lineShift_weight H x y q e hc.2.2 hy a b l hn
 have hb0:(lineShift H x y).coeff b≠0:=by
  intro hz
  simp [c3,hz] at hn
 have hb:=(Polynomial.le_natDegree_of_ne_zero hb0).trans (lineShift_degree_le H x y)
 exact (mem_input s h q e a b l).mpr ⟨ha,hb.trans_lt hc.2.1,by simpa using hw⟩
lemma residual_of_mem (R H:Tri) (x:F) (y:F[X]) (s:ℕ)
  (hm:(Polynomial.X:Tri)^s*lineShift H x y∈residualIdeal s (lineShift R x y)):
  Residual R H x y s:=by
 obtain ⟨A,B,he⟩:=Ideal.mem_span_pair.mp hm
 let inv:=shiftHom (-(Polynomial.C x)) (-y)
 have hi (G:Tri):inv (lineShift G x y)=G:=by
  change shiftHom (-(Polynomial.C x)) (-y) (shiftHom (Polynomial.C x) y G)=G
  simpa [inv] using shiftHom_inverse (-(Polynomial.C x)) (-y) G
 have hx:inv (U:Tri)=xLine x:=by
  simp [inv,U,xLine,shiftHom,Polynomial.taylor_apply,sub_eq_add_neg]
 have hv:inv (Polynomial.X:Tri)=yLine y:=by
  simp [inv,yLine,shiftHom,Polynomial.taylor_apply,sub_eq_add_neg]
 have he':=congrArg inv he
 simp only [map_add,map_mul,map_pow,hi,hx,hv] at he'
 exact ⟨inv A,inv B,by simpa only [mul_comm] using he'.symm⟩
end P64C7Auxiliary
end ProximityPrize.SubmissionBinaryLower
end
section
/-!
# Residual divisibility along the finite flow
At a point missing from a curve, the vertical factor has constant coefficient
coprime to the horizontal prime. Coefficient induction cancels that factor
without constructing an infinite implicit-function solution.
-/
namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7Residual
open Polynomial P64C6Coordinates P64C7Auxiliary BCHKSSubstitutionVanish
section Cancellation
variable {B:Type*} [CommRing B] [IsDomain B]
theorem cancel_coefficients (π:B) (hπ:Prime π) (s m:ℕ)
  (g h:PowerSeries B) (hunit: ¬ π ∣ PowerSeries.constantCoeff g)
  (hprod: ∀ ρ≤m,π^s ∣ PowerSeries.coeff ρ (g*h)):
  ∀ ρ≤m,π^s ∣ PowerSeries.coeff ρ h:=by
 classical
 intro ρ
 induction ρ using Nat.strong_induction_on with
 | ind ρ ih=>
  intro hρ
  have hsum:π^s ∣ ∑ p∈(Finset.antidiagonal ρ).erase (0,ρ),
    PowerSeries.coeff p.1 g*PowerSeries.coeff p.2 h:=by
   apply Finset.dvd_sum
   intro p hp
   obtain ⟨hne,hp⟩:=Finset.mem_erase.mp hp
   have he:=Finset.mem_antidiagonal.mp hp
   have hlt:p.2 < ρ:=by
    by_contra hn
    apply hne
    apply Prod.ext <;> omega
   exact dvd_mul_of_dvd_right (ih p.2 hlt (hlt.le.trans hρ)) _
  have hh:=hprod ρ hρ
  rw [PowerSeries.coeff_mul,
   ← Finset.sum_erase_add _ _ (show (0,ρ)∈Finset.antidiagonal ρ by simp)] at hh
  have hc:π^s ∣ PowerSeries.coeff 0 g*PowerSeries.coeff ρ h:=by
   simpa only [add_sub_cancel_left] using dvd_sub hh hsum
  exact hπ.pow_dvd_of_dvd_mul_left s
   (by simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hunit) hc
end Cancellation
variable {F:Type*} [Field F]
noncomputable local instance:CommRing (Polynomial F):=AddMonoidAlgebra.commRing
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
lemma theta_xLine (R:Tri) (P:F[X]) (x z:F) (m:ℕ):
  theta R P z m (xLine x)=PowerSeries.C (Polynomial.X - Polynomial.C x):=by
 rw [theta_eq_curveEval]
 simp [xLine,reorder,P64C6Res.curveEval,P64C6Flow.Ev,
  Polynomial.Bivariate.swap_Y,Polynomial.Bivariate.swap_C_C]
lemma triEval_yLine (P y:F[X]) (z:F):
  triEval (yLine y) z P=P - Polynomial.C (y.eval z):=by
 simp [yLine,triEval,specializeZ]
/-- A residual auxiliary contributes the full horizontal multiplicity at a missing point. -/
theorem theta_residual_order (R H:Tri) (x z:F) (P y:F[X]) (s m ρ:ℕ)
  (hflat:Residual R H x y s) (hmiss:P.eval x≠y.eval z)
  (hcurve:triEval R z P=0) (hρ:ρ≤m):
  (Polynomial.X - Polynomial.C x)^s ∣ PowerSeries.coeff ρ (theta R P z m H):=by
 obtain ⟨A,B,he⟩:=hflat
 let π:F[X]:=Polynomial.X - Polynomial.C x
 let g:=theta R P z m (yLine y)^s
 have hunit: ¬ π ∣ PowerSeries.constantCoeff g:=by
  rw [Polynomial.dvd_iff_isRoot]
  change ¬ Polynomial.eval x (PowerSeries.constantCoeff g)=0
  dsimp [g]
  rw [map_pow,constantCoeff_theta,triEval_yLine]
  simpa using pow_ne_zero s (sub_ne_zero.mpr hmiss)
 apply cancel_coefficients π (Polynomial.prime_X_sub_C x) s m g (theta R P z m H) hunit
  (fun k hk=> ?_) ρ hρ
 have hmul:(PowerSeries.X:PowerSeries (F[X]))^(m+1) ∣ theta R P z m (R*B):=by
  rw [map_mul]
  exact dvd_mul_of_dvd_left (theta_self R P z m hcurve) _
 have hz:=PowerSeries.X_pow_dvd_iff.mp hmul k (by omega)
 have ht:=congrArg (theta R P z m) he
 rw [map_mul,map_pow,map_add,map_mul,map_pow,theta_xLine] at ht
 change g*theta R P z m H=_ at ht
 rw [ht,map_add,hz,add_zero, ← map_pow,PowerSeries.coeff_C_mul]
 exact dvd_mul_right _ _
end P64C7Residual
end ProximityPrize.SubmissionBinaryLower
end
end
