import ProximityPrize.SubmissionLower.ShiftAxes20
/-! Convert independent short strings to independent columns of bounded first degree. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Submodule LinearMap
variable{K E:Type*} [Field K][Field E][Algebra K E]
 {x y p h:E}{m n t a b i j:ℕ}
theorem t9U{j:ℕ}(hp:p∈fuK K x y b n)(hm:j+n≤ m):
  y^j*p∈fuK K x y b m:=by
 have h:fuK K x y b n≤(fuK K x y b m).comap (LinearMap.mulLeft K (y^j)):=by
  apply t9w
  intro i hi k hk
  rw[Submodule.mem_comap,LinearMap.mulLeft_apply,←mul_assoc,mul_comm (y^j),mul_assoc,←pow_add]
  exact t8n hi (by omega)
 exact h hp
theorem t9T(h₀:h∈fuK K x y 1 (t+1))(h₁:x^b*h∈fuK K x y b (t+1))
  (hp:p∈fuK K x y b (n+1))(hi:i≤1):
  (h*x^i)*p∈fuK K x y b (n+t+1):=by
 have hstep:fuK K x y b (n+1) ≤
   (fuK K x y b (n+t+1)).comap (LinearMap.mulLeft K (h*x^i)):=by
  apply t9w
  intro j hj k hk
  rw[Submodule.mem_comap,LinearMap.mulLeft_apply,
   show h*x^i*(x^j*y^k)=y^k*(x^(i+j)*h) by rw[pow_add];ring]
  refine t9U (n:=t+1) ?_ (by omega)
  by_cases he:i+j=b
  · rwa[he]
  exact nrm h₀ (by omega)
 exact hstep hp
theorem t9S(hb:0<b)(h₀:h∈fuK K x y 1 (t+1))
  (h₁:x^b*h∈fuK K x y b (t+1))(hi:i≤n):
  h^n*x^i∈fuK K x y b (n*t+1):=by
 induction n generalizing i with
 | zero=>
  rw[show i=0 by omega,pow_zero,one_mul]
  exact t9y hb (by omega)
 | succ n ih=>
  rw[Nat.succ_mul]
  cases i with
  | zero=>
   simpa only[pow_succ,pow_zero,mul_one,mul_comm] using
    t9T h₀ h₁ (ih (i:=0) (by omega)) (i:=0) (by decide)
  | succ i=>
   rw[show h^(n+1)*x^(i+1)=h*x^1*(h^n*x^i) by rw[pow_succ,pow_succ];ring]
   exact t9T h₀ h₁ (ih (by omega)) le_rfl
theorem exchange(hb:0<b)(h₀:h∈fuK K x y 1 (t+1))
  (h₁:x^b*h∈fuK K x y b (t+1))(hn:h≠0)
  (hi:LinearIndependent K (fun v:Fin m×Fin n=>x^v.1.val*y^v.2.val)):
  m*n≤finrank K (fuK K x y b (m*t+n)):=by
 have hl:=t9v (pow_ne_zero m hn) hi
 have he (v:Fin m×Fin n):
   h^m*(x^v.1.val*y^v.2.val)∈fuK K x y b (m*t+n):=by
  rw[←mul_assoc,mul_comm _ (y^v.2.val)]
  apply t9U (t9S hb h₀ h₁ v.1.isLt.le)
  omega
 simpa only[Fintype.card_prod,Fintype.card_fin] using t72 hl he
end ahk.Shift
