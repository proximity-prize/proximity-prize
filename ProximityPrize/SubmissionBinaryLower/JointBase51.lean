import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalJetNative44
import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalFieldSplit1044
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open B6444Field
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
noncomputable section
def limit51 (j:ℕ):ℕ:=if j=5 then 146 else if j=6 then 36 else 16
def hiList51 (j:ℕ):List BF64:=if j=5 then high5 else if j=6 then high6 else high7
def loList51 (j:ℕ):List BF64:=if j=5 then low5 else if j=6 then low6 else low7
def hi51 (j:ℕ):K[X]:=linear emb (hiList51 j)
def lo51 (j:ℕ):K[X]:=linear emb (loList51 j)
def lower51 (j:ℕ):K[X]:=linear emb ((hiList51 j).take (j+2))
def sub51 (F:Fin 3→K[X]) (p e:K[X]):K[X]:=F 0*e^2+F 1*p*e+F 2*p^2
def hat51 (j:ℕ) (F:Fin 3→K[X]):K[X]:=
  (F 0)^(2^(j+2))+(F 1)^(2^(j+2))*lo51 j+(F 2)^(2^(j+2))*lo51 j^2
def aux51 (j:ℕ) (F G:Fin 3→K[X]) (p e:K[X]):K[X]:=
  e*hat51 j F+(lower51 j*e+p)*hat51 j G
def upperList51 (j:ℕ):List BF64:=
  if j=5 then [elt 5350820038331330747,elt 8613978429838502255,elt 14261670969345297925,elt 12254737762656960975,elt 10182419844843396460,elt 17961042017278059423,elt 17727181491632236913,elt 1] else
  if j=6 then [elt 9365273550423700524,elt 12196315139988160447,elt 4351768033929145628,elt 13314419174675038603,elt 17020920402517488704,elt 1] else
  [elt 11315704555358001698,elt 1941676643762701076,elt 16699239230513675819,elt 1]
def upper51 (j:ℕ):K[X]:=linear emb (upperList51 j)

theorem hi_eq51 {j:ℕ} (hj:j=5 ∨ j=6 ∨ j=7) :
    hi51 j=lower51 j+upper51 j^(2^(j+2)):=by
  have cert: hiList51 j=plus ((hiList51 j).take (j+2)) (shift (j+2) (upperList51 j)):=by
    rcases hj with rfl|rfl|rfl <;> decide +kernel
  unfold hi51 lower51 upper51 linear
  conv => lhs; rw [cert,lplus,lshift]

theorem deg51 {j:ℕ} (hj:j=5 ∨ j=6 ∨ j=7) :
    (upper51 j).natDegree=524288/2^j/2^(j+2) ∧
    (lower51 j).natDegree≤2^(j+1) ∧ (lo51 j).natDegree=2^(j+1):=by
  refine ⟨?_,linear_degree_le emb _ _ (List.length_take_le _ _),linear_degree emb _ _
    (by rcases hj with rfl|rfl|rfl <;> decide) (by rcases hj with rfl|rfl|rfl <;> decide +kernel)⟩
  rcases hj with rfl|rfl|rfl
  · exact linear_degree emb (upperList51 5) 7 (by decide) (by decide +kernel)
  · exact linear_degree emb (upperList51 6) 5 (by decide) (by decide +kernel)
  · exact linear_degree emb (upperList51 7) 3 (by decide) (by decide +kernel)

private theorem lo_unit_aux51 (x:BF64) (xs:List BF64) (nz:x≠0):
    IsUnit (linear emb (x::xs)).derivative:=by
  rw [linear_cons,expand_eq_comp_X_pow,derivative_add,derivative_comp_X_sq_char2,
    add_zero,derivative_mul,derivative_C,zero_mul,zero_add,derivative_X,mul_one]
  exact isUnit_C.mpr (IsUnit.mk0 _ ((_root_.map_ne_zero emb).mpr nz))

theorem lo_unit51 {j:ℕ} (hj:j=5 ∨ j=6 ∨ j=7) : IsUnit (lo51 j).derivative:=by
  rcases hj with rfl|rfl|rfl <;>
    simp only [lo51,loList51,low5,low6,low7,if_true,if_false,show (6:ℕ)≠5 by decide,
      show (7:ℕ)≠5 by decide,show (7:ℕ)≠6 by decide] <;>
    exact lo_unit_aux51 _ _ (by decide +kernel)

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
