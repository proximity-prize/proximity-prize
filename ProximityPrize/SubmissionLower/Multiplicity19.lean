import ProximityPrize.SubmissionLower.Substitute19
import Mathlib.Algebra.Polynomial.FieldDivision
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 18000
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bn8
open Finset MvPolynomial abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{I:Ideal (Poly E)}{ι:Type}{T:Finset ι}{j:ι→J→E}
  {M:aeH E J}{d:Derivation ℤ E E}{u:ℚ}
  {l s v S V n m k p b c:ℕ}{H Q U W:Poly E}
variable{D Z₀:Poly E}{R:Polynomial (Poly E)}{δ:Derivation ℤ F F}
  {w:ℕ}{x:F}
variable{r:ℕ}
theorem Bidegree.dOR(h:Bidegree R n w)(k:ℕ):
  Bidegree (Polynomial.derivative^[k] R) (n-k) (w-4*k):=by
 intro i hi
 rw[Polynomial.coeff_iterate_derivative] at hi ⊢
 have h₀:R.coeff (i+k)≠0:=fun he=>hi (by rw[he,smul_zero])
 obtain⟨ha,hb,hc⟩:=h (i+k) h₀
 have scalar:=fun (a:E)=>And.intro (hc.1.alo a) (hc.2.alo a)
 refine⟨by omega,by omega,?_⟩
 have hh:=scalar ((i+k).descFactorial k)
 rw[map_natCast] at hh
 rw[nsmul_eq_mul]
 exact⟨hh.1.mono (by omega),hh.2.mono (by omega)⟩
theorem dPy(R:Polynomial (Poly E))(k:ℕ):
  (Polynomial.derivative^[k] R).natDegree≤R.natDegree:=by
 induction k with
 | zero=>exact le_rfl
 | succ k ih=>
  rw[Function.iterate_succ_apply']
  exact(Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans ih)
theorem dPB[CharP F p]{P:Polynomial F}(hr:r≤p)
  (hz:∀i<r,(Polynomial.derivative^[i] P).eval x=0):
  (Polynomial.X-Polynomial.C x)^r∣P:=by
 by_cases hp:P=0
 · rw[hp];exact dvd_zero _
 cases r with
 | zero=>rw[pow_zero];exact one_dvd _
 | succ r=>
  apply(Polynomial.le_rootMultiplicity_iff hp).mp
  apply Polynomial.lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' hp
   (fun i hi=>hz i (Nat.lt_succ_of_le hi))
  intro i hi hne
  rw[mem_nonZeroDivisors_iff_ne_zero]
  exact fun h=>(show i<p by omega).not_ge
   (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) ((CharP.cast_eq_zero_iff F p i).mp h))
end aaa.bn8
end
