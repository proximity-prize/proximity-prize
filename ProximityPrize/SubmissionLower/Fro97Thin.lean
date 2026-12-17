import ProximityPrize.SubmissionLower.Fro97Shift
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2300000
namespace Fro97
open Koala6977.HigherDetect
open Koala6979.Part41 Koala6979.Part41.Pivot87
open Koala6978.Jet4.Subcase2bCore
open MvPolynomial Finset
open K1_13 (InBox Shape)
noncomputable section
variable {K:Type*} [Field K]
local notation "Jet" => MvPolynomial (Fin 4) K
local notation "q" => K1.p

variable [CharP K K1.p]
def grade (e:Exp):ℕ:=e 2%q + e 3%q

theorem jump {f:Jet} {e:Exp} {i:Fin 4}
    (hi:i=2 ∨ i=3) (hm:e∈(pderiv i f).support):
    ∃ d ∈ f.support,grade d=grade e+1:=by
  have hn:=mem_support_iff.mp hm
  rw [coeff_pderiv,←Nat.cast_succ] at hn
  obtain ⟨hl,hr⟩:=mul_ne_zero_iff.mp hn
  refine ⟨e+Finsupp.single i 1,mem_support_iff.mpr hl,?_⟩
  have hno:¬q∣e i+1:=fun h=>hr ((CharP.cast_eq_zero_iff K q _).mpr h)
  have he:(e i+1)%q=e i%q+1:=by
    rw [←Nat.mod_add_mod]
    apply Nat.mod_eq_of_lt
    change ¬2130706433∣e i+1 at hno
    change e i%2130706433+1<2130706433
    omega
  unfold grade
  rcases hi with rfl|rfl <;> simp [he] <;> omega

theorem climbs (f:Jet) (i:Fin 4) (hi:i=2 ∨ i=3) (n:ℕ) (e:Exp)
    (hm:e∈((pderiv i)^[n] f).support):
    ∃ d ∈ f.support,grade d=grade e+n:=by
  induction n generalizing e with
  | zero=>exact ⟨e,hm,rfl⟩
  | succ n ih=>
    rw [Function.iterate_succ_apply'] at hm
    obtain ⟨z,hz,he⟩:=jump hi hm
    obtain ⟨d,h,hd⟩:=ih z hz
    exact ⟨d,h,by omega⟩

theorem thin (f:Jet) {s:ℕ} (h:∀e∈f.support,grade e<s) (i j:ℕ) (eq:i+j=s):
    (dir ![0,0,1,0])^[i] ((dir ![0,0,0,1])^[j] f)=0:=by
  rw [show (dir ![0,0,1,0] : Jet → Jet) = pderiv 2 from funext dir2_99,
    show (dir ![0,0,0,1] : Jet → Jet) = pderiv 3 from funext dir3_99]
  by_contra hn
  obtain ⟨e,he⟩:=support_nonempty.mpr hn
  obtain ⟨z,hz,eq1⟩:=climbs _ 2 (Or.inl rfl) _ e he
  obtain ⟨d,hd,eq2⟩:=climbs _ 3 (Or.inr rfl) _ z hz
  have:=h d hd
  omega
end
end Fro97

