import ProximityPrize.SubmissionBinaryLower.TailCapture49
import ProximityPrize.SubmissionBinaryLower.BandContact70
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Band70
open Polynomial B6401ContactKerD B6401QuotInterp B6402SeedCoordinates
open B6402FilteredJets B6402ProductJets B6402PrimarySystem B6402QuotientSpace
open B6402LocalSupport B6402ExceptionalSupport B6402ExceptionalSystem P64Found
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => LocalPoly (Polynomial K)
noncomputable local instance tailOne : CommRing (Polynomial K) := AddMonoidAlgebra.commRing
noncomputable local instance tailTwo : CommRing (Polynomial (Polynomial K)) := AddMonoidAlgebra.commRing
noncomputable local instance tailThree : CommRing (Fibre K) := AddMonoidAlgebra.commRing
open B6402ExceptionalInterpolation B6402ExceptionalFibres
variable {U:Type*} [AddCommGroup U] [Module K U]
theorem covered70 (F:(Fibre K)[X]) (a L:Fibre K)
  (g:U →ₗ[K] (Fibre K)[X]) (Q:ℕ→U →ₗ[K] Fibre K) (u:U)
  (mR J T H d b:ℕ) (hT:H≤ T) (hd:d≤ J)
  (hF: ∀ j,Bounds (F.coeff (j+1)) (2*(j+1)) 5 H)
  (ha:Bounds a 0 5 0) (hL:Bounds L 0 d H)
  (hG: ∀ j,j<b → Bounds ((g u).coeff j) (mR+2*j) J T)
  (hQ: ∀ i< b,Bounds (Q i u) (mR+2*i) (J+5*i-d) (T+i*H-H)):
  ∀ i< b,errorTerm F a L g Q i u∈supp (testBox49 mR J T H i):=by
 have step (i:ℕ) (hi:i≤ b) (j:ℕ) (hj:i+j<b):
   Bounds ((layer F a g Q i u).coeff j) (mR+2*(i+j)) (J+5*i) (T+i*H):=by
  induction i generalizing j with
  | zero=> simpa [layer] using hG j (by omega)
  | succ i ih=>
   have ha':=ha.mul (ih (by omega) (j+1) (by omega))
   have hf':=(hF j).mul (hQ i (by omega))
   change Bounds (((Polynomial.C a*(layer F a g Q i u)-F*Polynomial.C (Q i u)).divX).coeff j) _ _ _
   rw[coeff_divX,coeff_sub,coeff_C_mul,coeff_mul_C]
   apply (ha'.mono (by omega) (by omega) (by rw[Nat.succ_mul];omega)).sub
   apply hf'.mono (by omega) (by omega) (by rw[Nat.succ_mul];omega)
 intro i hi
 apply (in_box _ _ _ _).mpr
 have one:=step i hi.le 0 (by omega)
 have two:=hL.mul (hQ i hi)
 change Bounds (((layer F a g Q i u).coeff 0)-L*(Q i u)) _ _ _
 apply (one.mono (by omega) le_rfl le_rfl).sub
 exact two.mono (by omega) (by omega) (by omega)
variable {s J T H d b:ℕ}
theorem detects70 (F:(Fibre K)[X]) (a L:Fibre K) (g:U →ₗ[K] (Fibre K)[X])
  (v:U × ACols49 K s J T H d b) (hH:H≤ T) (hd:d≤ J)
  (hF: ∀ j,Bounds (F.coeff (j+1)) (2*(j+1)) 5 H)
  (ha:Bounds a 0 5 0) (hL:Bounds L 0 d H)
  (hG: ∀ j,j<b → Bounds ((g v.1).coeff j) (s+2*j) J T)
  (zero:tests49 F a L g v=0):remainderConditions F a L b (g v.1):=
 by
  let gg:=g.comp (LinearMap.fst K U (ACols49 K s J T H d b))
  let qq:=quotient49 (K:=K) (U:=U) (s:=s) (J:=J) (T:=T) (H:=H) (d:=d) (b:=b)
  have cov:=covered70 F a L gg qq v s J T H d b hH hd hF ha hL hG (quotient_bounds49 v)
  exact kernel_remainder F a L gg qq b (testBox49 s J T H) v cov zero

theorem restore {A:Type*} [CommRing A] (F:A[X]) (a L:A) (eq:F.coeff 0=a*L)
    (n:ℕ) (G V:A[X]) (h:remainderConditions F a L n G) :
    remainderConditions F a L n (G+F*V):=by
  induction n generalizing G V with
  | zero=> exact True.intro
  | succ n ih =>
    obtain ⟨q,hq,hs⟩:=h
    refine ⟨q+a*V.coeff 0,?_,?_⟩
    · rw[coeff_add,mul_coeff_zero,eq,hq]
      ring
    have aux:Polynomial.C a*(G+F*V)-F*Polynomial.C (q+a*V.coeff 0) =
        Polynomial.C a*G-F*Polynomial.C q+(F*(Polynomial.C a*V.divX))*Polynomial.X := by
      have e:=V.divX_mul_X_add
      rw[map_add,map_mul]
      linear_combination -F*Polynomial.C a*e
    have hd (Q:A[X]) : (Q*Polynomial.X).divX=Q := by ext j; rw[coeff_divX,coeff_mul_X]
    rw[aux,divX_add,hd]
    exact ih _ _ hs
end
end ProximityPrize.SubmissionBinaryLower.Band70

set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Band70
open Polynomial B6401ContactKerD B6401QuotInterp B6402SeedCoordinates
open B6402FilteredJets B6402ProductJets B6402PrimarySystem B6402QuotientSpace
open B6402LocalSupport B6402ExceptionalSupport B6402ExceptionalSystem P64Found
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => LocalPoly (Polynomial K)
noncomputable local instance : CommRing (Polynomial K) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial K)) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Fibre K) := AddMonoidAlgebra.commRing
open scoped Classical
open B6402MixedDegree B6402ExceptionalInterpolation
def pad (J:ℕ):ℕ:=2*J+1
abbrev Pick (m M s r J q T:ℕ) :=
  {a:Seeds m s q T // chosen M r J a.1.1}
def length71 (J s r:ℕ):ℕ:=if r<s then J else J+s
abbrev RV (K:Type*) {I:Type*} (M r:I→ℕ) (J s q T:ℕ) :=
  (i:I) → Pick (pad J) (M i) s (r i) (length71 J s (r i)) q T → K
abbrev AV (K:Type*) {I:Type*} (M k r:I→ℕ) (J s q T H:ℕ) :=
  (i:I) → Pick (pad J-k i) (M i-k i) (s-1) (r i) (length71 J s (r i)-5) q (T-H) → K

def includeV {m M s r J q T:ℕ} :
    (Pick m M s r J q T → K) →ₗ[K] (Seeds m s q T → K) :=
  LinearMap.pi fun a => if h:chosen M r J a.1.1 then LinearMap.proj ⟨a,h⟩ else 0

theorem include_chosen {m M s r J q T:ℕ} (v:Pick m M s r J q T → K)
    (i:LocalBasisIdx m s) (hn:decode (localWidth q T) (includeV v) i≠0) :
    chosen M r J i.1 := by
  by_contra bad
  apply hn
  have e: (fun j => includeV v ⟨i,j⟩) = (0:Fin (localWidth q T i)→K) := by
    funext j
    simp [includeV,bad]
  unfold decode
  rw[e,map_zero]
  rfl

theorem include_unique {m M s r J q T:ℕ} (v:Pick m M s r J q T → K)
    (z:∀i,decode (localWidth q T) (includeV v) i=0) : v=0 := by
  funext a
  rcases a with ⟨⟨i,j⟩,h⟩
  have e:=congrArg (fun p:K[X] => p.coeff j.val) (z i)
  simp only [decode_coeff,coeff_zero] at e
  simpa [includeV,h] using e

variable {I:Type*} {w W WF J s q T H:ℕ}
variable (M k r:I→ℕ) (x:I→K) (y:I→K[X]) (fc:KerDIdx w WF 1→K[X])

def injectAll :
    AV K M k r J s q T H →ₗ[K] B6402PrimarySystem.Aux K (fun _=>pad J) k s 1 q T H :=
  LinearMap.pi fun i => includeV.comp (LinearMap.proj i)

def system :
    (Global K w W s q T × AV K M k r J s q T H) →ₗ[K] RV K M r J s q T :=
  LinearMap.pi fun i => LinearMap.pi fun a =>
   (LinearMap.proj a.1).comp ((LinearMap.proj i).comp
    ((primary (fun _=>pad J) k x y fc).comp
     ((LinearMap.fst K _ _).prod ((injectAll M k r).comp (LinearMap.snd K _ _)))))

def evalV {m s q T:ℕ} : (Seeds m s q T → K) →ₗ[K] (Fibre K)[X] where
  toFun v:=multiplier (decode (localWidth q T) v)
  map_add' a b:=by simp only[multiplier,decode_add,locC,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' a b:=by
    simp only[multiplier,decode_smul,locC,map_mul,mul_assoc,←Finset.mul_sum]
    rw[Algebra.smul_def];rfl

def residual (i:I) :
    (Global K w W s q T × AV K M k r J s q T H) →ₗ[K] (Fibre K)[X] :=
  (localSource (x i) (y i)).comp (LinearMap.fst K _ _) -
    (LinearMap.mulLeft K (localized (x i) (y i) fc)).comp
     (evalV.comp ((LinearMap.proj i).comp ((injectAll M k r).comp (LinearMap.snd K _ _))))

variable [CharP K 2]
theorem residual_contact (hw:0<w) (hs:1≤s) (hJ:5≤J) (ht:H≤T)
    (hM:∀i,M i≤pad J)
    (hy:∀i,(y i).natDegree≤q)
    (bf:∀e,fc e≠0 → B6402SeedCoordinates.grade e.1≤5)
    (hf:mixed q (∑ e,cC (fc e)*kerDBasisPoly e.1)≤H)
    (u:Global K w W s q T × AV K M k r J s q T H)
    (bg:∀e,decode (width q T) u.1 e≠0 → B6402SeedCoordinates.grade e.1≤J)
    (hu:system M k r x y fc u=0) (i:I) :
    twOrdGE (residual M k r x y fc i u) (M i) ∧
    ∀ _ : r i<s, ∀a,a≤length71 J s (r i) → Bounds ((residual M k r x y fc i u).coeff a) (r i+2*a) (length71 J s (r i)) T := by
  have hj:J≤length71 J s (r i):=by unfold length71; split <;>omega
  have step:=band_contact (k:=k i) (r:=r i) hw hs (hJ.trans hj) ht (hM i) (x i) (y i) (hy i) fc
     (decode (width q T) u.1) (decode (localWidth q (T-H)) (includeV (u.2 i)))
     bf (fun e he => (bg e he).trans hj) (fun j h => (include_chosen _ _ h).2) hf
     (decode_with_grade (fun e:KerDIdx w W s => q*B6402SeedCoordinates.grade e.1) T u.1)
     (decode_with_grade (fun e:LocalBasisIdx (pad J-k i) (s-1) => q*localWeight e.1)
      (T-H) (includeV (u.2 i)))
  have checked:=(step (by
    intro j hj n hn
    have hl:n<localWidth q T j:=by unfold localWidth;omega
    exact congrFun (congrFun hu i) ⟨⟨j,n,hl⟩,hj⟩))
  exact ⟨checked.1,fun h a ha => checked.2 a (by unfold pad; rw[length71,if_pos h] at ha ⊢;omega)⟩
end
end ProximityPrize.SubmissionBinaryLower.Band70
