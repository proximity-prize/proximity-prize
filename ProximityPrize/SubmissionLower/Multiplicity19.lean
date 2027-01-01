import ProximityPrize.SubmissionLower.RadialFinal19
import ProximityPrize.SubmissionLower.EntryPocket
import Mathlib.Algebra.Polynomial.FieldDivision
set_option autoImplicit false
section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
set_option linter.all false
noncomputable section
namespace Aster71.Integral19
open Finset Polynomial
variable {Γ K : Type} [LinearOrderedCommGroupWithZero Γ] [Field K]

namespace Levels
variable {A B d : ℕ} {yBoundary19 : ℕ → K} {F : Levels K}

def Base (F : Levels K) (v : Valuation K Γ) := ∀ c ∈ F.part 0, v c ≤ 1

def PairBox (F : Levels K) (A B : ℕ) (yBoundary19 : ℕ → K) : Prop :=
  ∀ i < 4, ∀ j < 4, ∀ (m n e : ℕ), m+n ≤ A*e → i*m+j*n ≤ B*e →
    yBoundary19 i ^ m * yBoundary19 j ^ n ∈ F.part e

def Price (F : Levels K) (A B : ℕ) (yBoundary19 : ℕ → K) (y : K) (d : ℕ) : Prop :=
  ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (U V : Γ),
    F.Base v → 1 ≤ U → 1 ≤ V → (∀ i < 4,v (yBoundary19 i) ≤ U*V^i) →
    v y ≤ (U^A*V^B)^d

theorem PairBox.faces (box : F.PairBox A B yBoundary19)
    (v : Valuation K Γ) (T : Γ) (ht : 1 ≤ T)
    (h : ∀ n, ∀ x ∈ F.part n, v x ≤ T^n) :
    Faces A B (fun i => v (yBoundary19 i)) T := by
  have single (i : ℕ) (hi : i < 4) (m e : ℕ) (hl : m ≤ A*e) (hu : i*m ≤ B*e) :
      v (yBoundary19 i) ^ m ≤ T ^ e := by
    have hv := h _ _ (box i hi i hi m 0 e (by simpa) (by simpa))
    simpa using hv
  refine ⟨ht,?_,?_,?_⟩
  · intro j hj hl
    simpa using single j hj A 1 (by simp) (by simpa [mul_comm] using hl)
  · intro i hi hu
    exact single i hi B i hu.le (by rw [mul_comm])
  intro i hi j hj hu hl
  have hij : j ≤ i := by
    by_contra! hji
    exact (not_le.mpr hu) ((Nat.mul_le_mul_left A hji.le).trans hl)
  have he : B-A*j + (A*i-B) ≤ A*(i-j) := by
    rw [Nat.mul_sub]
    omega
  have he' : i*(B-A*j)+j*(A*i-B) ≤ B*(i-j) := by
    have hu' := Nat.sub_add_cancel hu.le
    have hl' := Nat.sub_add_cancel hl
    have hij' := Nat.sub_add_cancel hij
    nlinarith only [congrArg (fun x => i*x) hl',congrArg (fun x => j*x) hu',
      congrArg (fun x => B*x) hij']
  have hv := h _ _ (box i hi j hj _ _ _ he he')
  rwa [map_mul,map_pow,map_pow] at hv

theorem Price.from_pair {x : K} {a b m : ℕ} (ha : a*m ≤ A*d) (hb : b*m ≤ B*d)
    (h : ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (U V : Γ),
      F.Base v → 1 ≤ U → 1 ≤ V → (∀ i < 4, v (yBoundary19 i) ≤ U*V^i) → v x ≤ U^a*V^b) :
    F.Price A B yBoundary19 (x^m) d := by
  intro Γ _ v U V hf hu hv hY
  rw [map_pow,mul_pow,←pow_mul,←pow_mul]
  apply (pow_le_pow_left₀ zero_le (h Γ v U V hf hu hv hY) m).trans
  rw [mul_pow,←pow_mul,←pow_mul]
  exact mul_le_mul' (pow_le_pow_right₀ hu ha) (pow_le_pow_right₀ hv hb)

variable {L : Type} [Field L] [Algebra K[X] L] [IsFractionRing K[X] L]

def rootMap (K L : Type) [Field K] [Field L] [Algebra K[X] L] : K →+* L :=
  (algebraMap K[X] L).comp Polynomial.C

theorem tag_eq (x : K) (d : ℕ) : tag L x d = rootMap K L x * (tag L (1:K) 1)^d := by
  have h0 : rootMap K L x = tag L x 0 := by simp [rootMap,tag]
  rw [h0,tag_pow,tag_mul,zero_add,mul_one,one_pow,mul_one]

theorem tag_ne : tag L (1:K) 1 ≠ 0 := by
  intro h
  have he : monomial 1 (1:K) = 0 := IsFractionRing.injective K[X] L
    (show algebraMap K[X] L (monomial 1 (1:K)) = algebraMap K[X] L 0 by rw [map_zero]; exact h)
  have ht := congrArg (fun p : K[X] => p.coeff 1) he
  simp [coeff_monomial] at ht

/-- Restrict each test valuation on K(t) to K, then raise it once to realize
the two box scales. -/
theorem Price.valued {y : K} (hy : F.Price A B yBoundary19 y d)
    (ha : 0 < A) (box : F.PairBox A B yBoundary19)
    (zBoundary19 : ValuationSubring L) (hZ : F.ring L ≤ zBoundary19.toSubring) :
    zBoundary19.valuation (tag L y d) ≤ 1 := by
  let v := zBoundary19.valuation.comap (rootMap K L)
  let t := tag L (1:K) 1
  let T := (zBoundary19.valuation t)⁻¹
  have ht : 0 < zBoundary19.valuation t := by
    exact lt_of_le_of_ne zero_le (Ne.symm ((_root_.map_ne_zero zBoundary19.valuation).mpr tag_ne))
  have hT : 1 ≤ T := by
    apply (one_le_inv₀ ht).mpr
    apply (zBoundary19.valuation_le_one_iff t).mpr
    exact hZ (F.tag_mem.mpr (F.mono (Nat.zero_le _) F.one))
  have test (x : K) (n : ℕ) : zBoundary19.valuation (tag L x n) ≤ 1 ↔ v x ≤ T ^ n := by
    rw [tag_eq,map_mul,map_pow]
    change v x * (zBoundary19.valuation t)^n ≤ 1 ↔ v x ≤ (zBoundary19.valuation t)⁻¹^n
    rw [inv_pow,← one_div,le_div_iff₀ (pow_pos ht _)]
  have level (n : ℕ) (x : K) (hx : x ∈ F.part n) : v x ≤ T^n :=
    (test x n).mp ((zBoundary19.valuation_le_one_iff _).mpr (hZ (F.tag_mem.mpr hx)))
  obtain ⟨r,U,V,hr,hu,hv,he,hY⟩ := (box.faces v T hT level).scales ha
  have hb : F.Base (raised v r hr) := by
    intro x hx
    have h : v x ≤ 1 := by simpa using level 0 x hx
    change v x ^ r ≤ 1
    simpa using pow_le_pow_left₀ zero_le h r
  have hy' := hy _ (raised v r hr) U V hb hu hv hY
  apply (test y d).mpr
  apply le_of_pow_le_pow_left₀ hr.ne' zero_le
  rw [pow_right_comm T d r,← he]
  exact hy'

/-- Uniform transfer to original chart sections with a constant shift. -/
theorem Price.sections {y f g : K} {w : ℕ} (hy : F.Price A B yBoundary19 y d)
    (ha : 0 < A) (box : F.PairBox A B yBoundary19)
    (he : g*y=f) (hg : g ∈ F.part w) (hf : f ∈ F.part w) :
    ∃ m : ℕ, ∀ n : ℕ, ∃ p ∈ F.part (m*w+n*d), g^m*f^n = g^n*p :=
  F.bounds_clear (L:=FractionRing K[X]) he hg hf (hy.valued ha box)

end Levels
end Aster71.Integral19
end
end
section

end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Integral19
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
def frame(B:Box J)(φ:Poly E →+* F):Levels F where
 part n:={x | ∃f:Poly E,(B.chart E).lifts f n∧φ f=x}
 zero n:=⟨0,⟨0,by simp,by simp⟩,map_zero φ⟩
 one:=⟨1,⟨1,by simp,by simp⟩,map_one φ⟩
 plus:=by
  rintro n _ _ ⟨p,⟨p',hp,he⟩,rfl⟩ ⟨q,⟨q',hq,hf⟩,rfl⟩
  exact⟨p+q,⟨p'+q',(totalDegree_add ..).trans (max_le hp hq),by rw[map_add,he,hf]⟩,map_add ..⟩
 minus:=by
  rintro n _ ⟨p,⟨p',hp,he⟩,rfl⟩
  exact⟨-p,⟨-p',by simpa using hp,by rw[map_neg,he]⟩,map_neg ..⟩
 times:=by
  rintro m n _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
  exact⟨p*q,Pole.lifts_mul hp hq,map_mul ..⟩
 mono:=by
  rintro m n _ h ⟨p,hp,rfl⟩
  exact⟨p,Pole.lifts_mono hp h,rfl⟩
def coord(φ:Poly E →+* F)(i:ℕ):=
 if h:i<4 then φ (MvPolynomial.X ⟨i,h⟩) else 0
theorem boxes(φ:Poly E →+* F)(hS:B.S=fun _=>1)(hT:B.T=Fin.val):
  (frame B φ).PairBox B.a B.b (coord φ):=by
 intro i hi j hj m n e hs ht
 refine⟨(MvPolynomial.X (⟨i,hi⟩:J))^m*(MvPolynomial.X (⟨j,hj⟩:J))^n,B.lift ?_ ?_,?_⟩
 · rw[hS]
   apply WeightCap.mono ((WeightCap.var _).pow m |>.mul ((WeightCap.var _).pow n))
   simpa using hs
 · rw[hT]
   apply WeightCap.mono ((WeightCap.var _).pow m |>.mul ((WeightCap.var _).pow n))
   simpa[Nat.mul_comm m i,Nat.mul_comm n j] using ht
 rw[map_mul,map_pow,map_pow,coord,coord,dif_pos hi,dif_pos hj]
theorem bounded(B:Box J)(φ:Poly E →+* F)(p:Poly E):
  ∃n,φ p∈(frame B φ).part n:=by
 obtain⟨q,hq⟩:=(B.chart E).surjective p
 exact⟨q.totalDegree,p,⟨q,le_rfl,hq⟩,rfl⟩
theorem constant(B:Box J)(φ:Poly E →+* F)(a:E):
  φ (MvPolynomial.C a)∈(frame B φ).part 0:=by
 refine⟨_,B.lift ?_ ?_,rfl⟩
 · exact(WeightCap.const a).mono (Nat.zero_le _)
 · exact(WeightCap.const a).mono (Nat.zero_le _)
variable{G:Ideal (Poly E)}{f g:Poly E}{d:ℕ}
def Clear(B:Box J)(G:Ideal (Poly E))(f g:Poly E)(d:ℕ):Prop:=
 ∃m s:ℕ, ∀n:ℕ, ∃p,(B.chart E).lifts p (s+n*d)∧g^m*f^n-g^n*p∈G
theorem clear_of_price{y:F}
  (hS:B.S=fun _=>1)(hT:B.T=Fin.val)(hk:RingHom.ker φ=G)
  (he:φ g*y=φ f)(hy:(frame B φ).Price B.a B.b (coord φ) y d):
  Clear B G f g d:=by
 obtain⟨i,hi⟩:=bounded B φ f
 obtain⟨j,hj⟩:=bounded B φ g
 have ha:0<B.a:=(B.positive 0).trans (B.first 0)
 obtain⟨m,hm⟩:=hy.sections ha (boxes φ hS hT) he
  ((frame B φ).mono (le_max_right i j) hj) ((frame B φ).mono (le_max_left i j) hi)
 refine⟨m,m*(max i j),fun n=> ?_⟩
 obtain⟨_,⟨p,hp,rfl⟩,h⟩:=hm n
 refine⟨p,hp,?_⟩
 rw[←hk,RingHom.mem_ker,map_sub,map_mul,map_mul,map_pow,map_pow,map_pow,h,sub_self]
theorem clear_of_pair{y:F}{a b D:ℕ}
  (hS:B.S=fun _=>1)(hT:B.T=Fin.val)(hk:RingHom.ker φ=G)
  (he:φ g*y=φ f)(ha:a*D≤B.a*d)(hb:b*D≤B.b*d)
  (hv:∀(Γ:Type)[LinearOrderedCommGroupWithZero Γ](v:Valuation F Γ)(U V:Γ),
   (∀c,v (φ (MvPolynomial.C c))≤1)→1≤U→1≤V →
   (∀i:J,v (φ (MvPolynomial.X i))≤U*V^i.val)→v y≤U^a*V^b):
  Clear B G (f^D) (g^D) d:=by
 apply clear_of_price (y:=y^D) hS hT hk (by rw[map_pow,map_pow,←mul_pow,he])
 apply Levels.Price.from_pair ha hb
 intro Γ _ v U V hf hu hv' hY
 apply hv Γ v U V (fun c=>hf _ (constant B φ c)) hu hv'
 rintro ⟨i,hi⟩
 simpa[coord,hi] using hY i hi
end Aster71.Integral19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Integral19
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{ι:Type}{T:Finset ι}{j:ι→J→E}
 {G P:Ideal (Poly E)}{f g:Poly E}{d t:ℕ}{b c:ℚ}
theorem choose_scale(s:ℕ)(h:b*d<(t:ℚ)*c):
  ∃n:ℕ,0<n∧b*((s+n*d:ℕ):ℚ)≤((t*n:ℕ):ℚ)*c:=by
 have ht:0<(t:ℚ)*c-b*d:=sub_pos.mpr h
 obtain⟨n,hn⟩:=exists_nat_gt (b*s/((t:ℚ)*c-b*d))
 have hn':=(div_lt_iff₀ ht).mp hn
 refine⟨n+1,by omega,?_⟩
 push_cast
 linarith only[ht,hn']
theorem avoid(hp:P.IsPrime){m n:ℕ}{p:Poly E}
  (h:g^m*f^n-g^n*p∈P)(hf:f∉P)(hg:g∉P):p∉P:=by
 intro h'
 have he:=P.add_mem h (P.mul_mem_left (g^n) h')
 rw[sub_add_cancel] at he
 exact(hp.mem_or_mem he).elim (fun hh=>hg (hp.mem_of_pow_mem _ hh))
  (fun hh=>hf (hp.mem_of_pow_mem _ hh))
theorem at_site{x:J→E}{m n:ℕ}{p:Poly E}
  (h:g^m*f^n-g^n*p∈P)(ht:0<t)(hn:0<n)
  (hg:eval x g≠0)(hf:f∈thick x t):
  p∈P⊔thick x (t*n):=by
 let joinI:=P⊔thick x (t*n)
 have h₁:f^n∈joinI:=by
  apply Ideal.mem_sup_right
  rw[thick_eq_pow,pow_mul]
  rw[thick_eq_pow] at hf
  exact Ideal.pow_mem_pow hf _
 have h₂:=joinI.sub_mem (joinI.mul_mem_left (g^m) h₁) (show g^m*f^n-g^n*p∈joinI from
  Ideal.mem_sup_left h)
 rw[sub_sub_cancel] at h₂
 have h₃:eval x (g^n)≠0:=by rw[map_pow];exact pow_ne_zero _ hg
 apply Pole.cancel_jet (n:=t*n-1) h₃ _ h₂
 rw[Nat.sub_add_cancel (by exact Nat.mul_pos ht hn:1≤t*n)]
 exact le_sup_right
theorem Clear.surface(hc:Clear B G f g d)
  (hp:G.IsPrime)(hd:dim G=2)(h₁:f∉G)(h₂:g∉G)
  (ht:0<t)(hf:∀z∈T,f∈thick (j z) t)
  (hg:∀z∈T,eval (j z) g≠0)(hb:0≤b)(hpay:b*d<(t:ℚ)*c)
  (hu:RateCap (B.chart E) G T j (fun _=>1) 1 b):
  Cap (load G T j (fun _=>1)) 2 (c*coeff (B.chart E) G 2):=by
 obtain⟨m,s,hh⟩:=hc
 obtain⟨n,hn,hs⟩:=choose_scale s hpay
 obtain⟨p,hp',he⟩:=hh n
 exact hu.uniform (P:=G) (d:=2) hb (by decide) le_rfl hp hd (avoid hp he h₁ h₂)
  (lift_allowed hp') (fun z hz=>at_site he ht hn (hg z hz) (hf z hz)) (Nat.mul_pos ht hn) hs
theorem Clear.curve(hc:Clear B G f g d)
  (hle:G≤P)(hp:P.IsPrime)(hd:dim P=1)(h₁:f∉P)(h₂:g∉P)
  (ht:0<t)(hf:∀z∈T,f∈thick (j z) t)
  (hg:∀z∈T,eval (j z) g≠0)(hj:Set.InjOn j (T:Set ι))
  (hpay:(d:ℚ)<(t:ℚ)*c):
  Cap (load P T j (fun _=>1)) 1 (c*coeff (B.chart E) P 1):=by
 obtain⟨m,s,hh⟩:=hc
 obtain⟨n,hn,hs⟩:=choose_scale (b:=1) s (by rw[one_mul];exact hpay)
 rw[one_mul] at hs
 obtain⟨p,hp',he⟩:=hh n
 have hj':=curve_cut (v:=fun _=>t*n*1) hj hp hd (avoid hp (hle he) h₁ h₂)
  (lift_allowed hp') (fun z hz=>by simpa using at_site (hle he) ht hn (hg z hz) (hf z hz))
 rw[load_scale (w:=fun _=>1)] at hj'
 refine cap_cancel hj' (Nat.mul_pos ht hn) ?_
 rw[←mul_assoc]
 exact mul_le_mul_of_nonneg_right hs (coeff_nonneg hd.le)
end Aster71.Integral19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Integral19
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
section Triangular
variable{R:Type} [CommRing R]{η:Derivation ℤ R R}{ρ z:R}{e:ℕ}
def next(η:Derivation ℤ R R)(ρ:R)(e:ℕ)(z:R):=η z-z*((e:R)*ρ)
def tower(η:Derivation ℤ R R)(ρ:R)(e:ℕ)(z:R):ℕ→R
 | 0=>z
 | i+1=>next η ρ (e+i) (tower η ρ e z i)
theorem tower_mem{I:Ideal R}(ht:Tangent η I)(hz:z∈I)(ρ:R)(e i:ℕ):
  tower η ρ e z i∈I:=by
 induction i with
 | zero=>exact hz
 | succ i ih=>
  rw[tower,next]
  exact I.sub_mem (ht _ ih) (Ideal.mul_mem_right _ _ ih)
theorem still_of_tower{I:Ideal R}{n:ℕ}
  (h:∀i<n,tower η ρ e z i∈I):Still η I n z:=by
 have step (k i:ℕ) (hk:k+i≤n):Still η I k (tower η ρ e z i):=by
  induction k generalizing i with
  | zero=>intro j hj;omega
  | succ k ih=>
   have a:=ih (i+1) (by omega)
   have b:=(ih i (by omega)).mul (((e+i:ℕ):R)*ρ)
   have he:η (tower η ρ e z i) =
     tower η ρ e z (i+1)+tower η ρ e z i*(((e+i:ℕ):R)*ρ):=by
    rw[tower,next,sub_add_cancel]
   rintro (_|j) hj
   · exact h i (by omega)
   rw[Function.iterate_succ_apply,he,iter_add]
   exact I.add_mem (a j (by omega)) (b j (by omega))
 exact step n 0 (by omega)
end Triangular
variable{d:Derivation ℤ E E}{δ:Derivation ℤ F F}{M:Motion E J}
 {p e i j n:ℕ}{x y:F}{f g:Poly E}
/-- A term involves at most p jet factors, of total index at most e,
and no individual index exceeding n. -/
inductive Jets(φ:Poly E →+* F) (δ:Derivation ℤ F F):ℕ→ℕ→ℕ→F→ Prop
 | coeff (a:E):Jets φ δ 0 0 0 (φ (MvPolynomial.C a))
 | raw (i:ℕ):Jets φ δ 1 i i (δ^[i] (φ (MvPolynomial.X 0)))
 | sub {p e n:ℕ} {x y:F} (h:Jets φ δ p e n x) (h':Jets φ δ p e n y):
   Jets φ δ p e n (x-y)
 | mul {p e i j n:ℕ} {x y:F} (h:Jets φ δ p e n x) (h':Jets φ δ i j n y):
   Jets φ δ (p+i) (e+j) n (x*y)
 | mono {p e n p' e' n':ℕ} {x:F} (h:Jets φ δ p e n x)
   (hp:p≤p')(he:e≤e')(hn:n≤n'):Jets φ δ p' e' n' x
namespace Jets
theorem zero(φ:Poly E →+* F)(δ:Derivation ℤ F F)(p e n:ℕ):Jets φ δ p e n 0:=by
 simpa using (Jets.coeff (φ:=φ) (δ:=δ) 0).mono (Nat.zero_le p) (Nat.zero_le e) (Nat.zero_le n)
theorem add(h:Jets φ δ p e n x)(h':Jets φ δ p e n y):Jets φ δ p e n (x+y):=by
 simpa using h.sub ((zero φ δ p e n).sub h')
theorem scal(h:Jets φ δ p e n x)(c:E):Jets φ δ p e n (φ (MvPolynomial.C c)*x):=by
 simpa using ((Jets.coeff c).mono le_rfl le_rfl (Nat.zero_le n)).mul h
theorem rise(h:Jets φ δ p e n x)
  (hd:∀a:E,δ (φ (MvPolynomial.C a))=φ (MvPolynomial.C (d a))):
  Jets φ δ p (e+1) (n+1) (δ x):=by
 induction h with
 | coeff a=>rw[hd];exact(Jets.coeff _).mono le_rfl (by omega) (by omega)
 | raw i=>simpa only[Function.iterate_succ_apply'] using (Jets.raw (φ:=φ) (δ:=δ) (i+1))
 | sub _ _ ih iq=>rw[map_sub];exact ih.sub iq
 | @mul p e i j n x y hx hy ih iq=>
  rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  apply Jets.add
  · exact((hx.mono le_rfl le_rfl (Nat.le_succ _)).mul iq).mono le_rfl (by omega) le_rfl
  · rw[mul_comm]
    exact(ih.mul (hy.mono le_rfl le_rfl (Nat.le_succ _))).mono le_rfl (by omega) le_rfl
 | mono _ hp he hn ih=>
  exact ih.mono hp (Nat.succ_le_succ he) (Nat.succ_le_succ hn)
end Jets
structure Journey(φ:Poly E →+* F) (d:Derivation ℤ E E)
  (δ:Derivation ℤ F F)(M:Motion E J):Prop where
 init:M.value=0
 source:∀a:E,δ (φ (MvPolynomial.C a))=φ (MvPolynomial.C (d a))
 tangent:∀p,φ (M.differential d p)=φ M.D*δ (φ p)
 normal:δ (φ M.D)=φ M.R
/-- The differential is the genuine sample differential; only the price is computed in F. -/
def Row(φ:Poly E →+* F)(M:Motion E J)(δ:Derivation ℤ F F)
  (p e n:ℕ)(f:Poly E):=
 ∃x,Jets φ δ p e n x∧φ f=φ M.D^e*x
namespace Row
theorem rise(h:Row φ M δ p e n f)(u:Journey φ d δ M):
  Row φ M δ p (e+1) (n+1) (next (M.differential d) M.R e f):=by
 obtain⟨x,hx,he⟩:=h
 refine⟨δ x,hx.rise u.source,?_⟩
 rw[next,map_sub,map_mul,map_mul,map_natCast,u.tangent,he,Derivation.leibniz,
  Derivation.leibniz_pow,smul_eq_mul,smul_eq_mul,nsmul_eq_mul,smul_eq_mul,u.normal]
 cases e with
 | zero=>simp
 | succ e=>
  simp only[Nat.succ_sub_one,pow_succ,Nat.cast_succ]
  ring
theorem persist(h:Row φ M δ p e n f)(u:Journey φ d δ M)(i:ℕ):
  Row φ M δ p (e+i) (n+i) (tower (M.differential d) M.R e f i):=by
 induction i with
 | zero=>exact h
 | succ i ih=>exact ih.rise u
theorem mono{j k:ℕ}(h:Row φ M δ p e n f)(hp:p≤j)(hn:n≤k):
  Row φ M δ j e k f:=by
 obtain⟨x,hx,he⟩:=h
 exact⟨x,hx.mono hp le_rfl hn,he⟩
theorem zero:Row φ M δ p e n 0:=
 ⟨0,Jets.zero ..,by rw[map_zero,mul_zero]⟩
theorem mul(h:Row φ M δ p e n f)(h':Row φ M δ i j n g):
  Row φ M δ (p+i) (e+j) n (f*g):=by
 obtain⟨x,hx,he⟩:=h
 obtain⟨y,hy,hf⟩:=h'
 exact⟨x*y,hx.mul hy,by rw[map_mul,he,hf,pow_add];ring⟩
theorem sub(h:Row φ M δ p e n f)(h':Row φ M δ p e n g):
  Row φ M δ p e n (f-g):=by
 obtain⟨x,hx,he⟩:=h
 obtain⟨y,hy,hf⟩:=h'
 exact⟨x-y,hx.sub hy,by rw[map_sub,he,hf,mul_sub]⟩
theorem add(h:Row φ M δ p e n f)(h':Row φ M δ p e n g):
  Row φ M δ p e n (f+g):=by
 obtain⟨x,hx,he⟩:=h
 obtain⟨y,hy,hf⟩:=h'
 exact⟨x+y,hx.add hy,by rw[map_add,he,hf,mul_add]⟩
theorem scal(h:Row φ M δ p e n f)(c:E):
  Row φ M δ p e n (MvPolynomial.C c*f):=by
 obtain⟨x,hx,he⟩:=h
 exact⟨_,hx.scal c,by rw[map_mul,he,mul_left_comm]⟩
theorem sum{ι:Type}{s:Finset ι}{w:ι→ Poly E}
  (h:∀i∈s,Row φ M δ p e n (w i)):Row φ M δ p e n (∑i∈s,w i):=by
 induction s using Finset.induction_on with
 | empty=>rw[sum_empty];exact zero
 | @insert i s hi ih=>
  rw[sum_insert hi]
  exact(h i (mem_insert_self ..)).add (ih (fun j hj=>h j (mem_insert_of_mem hj)))
theorem prod{ι:Type}{s:Finset ι}{w:ι→ Poly E}{a:ι→ℕ}
  (h:∀i∈s,Row φ M δ 1 (a i) n (w i)):
  Row φ M δ s.card (∑i∈s,a i) n (∏i∈s,w i):=by
 induction s using Finset.induction_on with
 | empty=>
  rw[card_empty,sum_empty,prod_empty]
  exact⟨_,(Jets.coeff 1).mono le_rfl le_rfl (Nat.zero_le n),by simp⟩
 | @insert i s hi ih=>
  rw[card_insert_of_notMem hi,add_comm s.card,sum_insert hi,prod_insert hi]
  exact(h i (mem_insert_self ..)).mul (ih (fun j hj=>h j (mem_insert_of_mem hj)))
theorem flow(u:Journey φ d δ M)(i:ℕ):Row φ M δ 1 i i (M.flow d i):=by
 induction i with
 | zero=>
  rw[Motion.flow,u.init]
  exact⟨_,Jets.raw 0,by simp⟩
 | succ i ih=>
  have h:=(ih.rise u).scal ((i+1:E)⁻¹)
  rw[Motion.flow,Motion.step,MvPolynomial.C_eq_coe_nat]
  unfold next Motion.differential at h
  rwa[mul_comm _ ((i:Poly E)*M.R),mul_assoc] at h
theorem entry(u:Journey φ d δ M)(P Q:Polynomial E){k:ℕ}(hi:i<k):
  Row φ M δ 1 i i ((defect M.D (M.flow d) k P Q).coeff i):=by
 rw[Pole.Data.defect_coeff _ _ _ _ hi]
 have h (j:ℕ) (c:E):Row φ M δ 0 j i (M.D^j*MvPolynomial.C c):=
  ⟨_,(Jets.coeff c).mono le_rfl (Nat.zero_le j) (Nat.zero_le i),by rw[map_mul,map_pow]⟩
 refine(Row.mono (h _ _) (by decide) le_rfl).sub (Row.sum fun v hv=> ?_)
 have hs:v.1+v.2=i:=mem_antidiagonal.mp hv
 have hr:=(h v.1 (Q.coeff v.1)).mul ((flow u v.2).mono le_rfl (show v.2≤ i by omega))
 rw[hs] at hr
 exact hr
end Row
section Square
open Matrix
variable{I:Type} [Fintype I][DecidableEq I]
 {V W:Polynomial (Poly E)}{r k a b:ℕ}
def Slot(φ:Poly E →+* F)(M:Motion E J)(δ:Derivation ℤ F F)
  (n i j:ℕ)(f:Poly E):=f≠0→j≤ i∧Row φ M δ 1 (i-j) n f
/-- The matrix accounting follows QuinticLocal18.Pole.det, but the individual
jet index is bounded by n independently of the total order. -/
theorem determinant{U:Matrix I I (Poly E)}(l h:I→ℕ)
  (hp:∀i j,Slot φ M δ n (l i) (h j) (U i j))
  (hu:(∑i,l i)=r+∑i,h i):Row φ M δ (Fintype.card I) r n U.det:=by
 rw[Matrix.det_apply']
 refine Row.sum fun π _=> ?_
 rw[←map_intCast (MvPolynomial.C (σ:=J) (R:=E))]
 refine Row.scal ?_ _
 by_cases he: ∏i,U (π i) i=0
 · rw[he];exact Row.zero
 have hc (i:I):=hp (π i) i (prod_ne_zero_iff.mp he i (mem_univ i))
 have hw:(∑i,(l (π i)-h i))+(∑i,h i)=r+∑i,h i:=by
  rw[←sum_add_distrib]
  simp_rw [fun i=>Nat.sub_add_cancel (hc i).1]
  rwa[Equiv.sum_comp π l]
 have hv:(∑i,(l (π i)-h i))=r:=by omega
 have hm:=Row.prod (a:=fun i=>l (π i)-h i)
  (s:=univ) (w:=fun i=>U (π i) i) (fun i _=>(hc i).2)
 rwa[hv,card_univ] at hm
theorem shift(hV:∀i<k,Row φ M δ 1 i i (V.coeff i))(hi:i<k)(hn:i≤n):
  Slot φ M δ n i j ((V*Polynomial.X^j).coeff i):=by
 rw[Polynomial.coeff_mul_X_pow']
 split_ifs with hj
 · exact fun _=>⟨hj,(hV _ (by omega)).mono le_rfl (by omega)⟩
 exact fun h=>(h rfl).elim
theorem shifted(hV:∀i<k,Row φ M δ 1 i i (V.coeff i))
  (hW:∀i<k,Row φ M δ 1 i i (W.coeff i))(hi:i<k)(hn:i≤n)
  (j:Col a b):Slot φ M δ n i (index j) (shiftRow V W i j):=by
 cases j with
 | inl j=>exact shift hV hi hn
 | inr j=>exact shift hW hi hn
theorem square_row(hV:∀i<k,Row φ M δ 1 i i (V.coeff i))
  (hW:∀i<k,Row φ M δ 1 i i (W.coeff i))(hb:b≤a)(hk:2*a≤k):
  Row φ M δ (2*a) (a*a-b*b) (2*a-1) (square V W (a+b) (a-b)).det:=by
 have hcard:Fintype.card (Col (a+b) (a-b))=2*a:=by
  unfold Col
  rw[Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  omega
 have hc:=determinant (U:=square V W (a+b) (a-b)) (fun i=>(finSumFinEquiv i).val)
  index (n:=2*a-1) (fun i j=>shifted hV hW ((finSumFinEquiv i).isLt.trans_le (by omega))
   (by have:=(finSumFinEquiv i).isLt;omega) j) (r:=a*a-b*b)
   (by rw[Equiv.sum_comp finSumFinEquiv Fin.val];exact(square_identity hb).trans (add_comm _ _))
 rwa[hcard] at hc
variable{fam:Family}
theorem Journey.check(u:Journey φ d δ M)(basis:fam.MidBasis)
  (ι:Koala73.Protocol.K →+* E)(z:E)(hb:basis.d≤a)(hk:2*a≤k):
  Row φ M δ (2*a) (a*a-basis.d*basis.d) (2*a-1) (M.mid_check d basis ι z k a):=by
 unfold Motion.mid_check Family.MidBasis.sourceL Family.MidBasis.sourceR
 exact square_row (fun _ h=>Row.entry u _ _ h) (fun _ h=>Row.entry u _ _ h) hb hk
end Square
end Aster71.Integral19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Integral19
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{Γ:Type} [LinearOrderedCommGroupWithZero Γ]
 {v:Valuation F Γ}{U V:Γ}{m p e i n a b c j L r N:ℕ}
 {δ:Derivation ℤ F F}{M:Motion E J}
 {x y z W:F}{P f:Poly E}
namespace Balance
/-- A unit of derivative charge. -/
def unit(J₀ a₀:F)(m L:ℕ):F:=J₀^m*a₀^(L+1)
def hor(m c a L:ℕ):=m*c+a*(L+1)
def ver(m j b L:ℕ):=m*(j+1)+b*(L+1)
theorem regroup(x y z:Γ)(m L i:ℕ):
  x^m*(y^m*z^(L+1))^(i+4) =
   ((y^i*x)^m*z^(L+(L+1)*i))*(y^(4*m)*z^(3*L+4)):=by
 rw[mul_pow (y^m) _ (i+4),←pow_mul y,←pow_mul z,
  show(L+1)*(i+4)=(L+(L+1)*i)+(3*L+4) by ring,pow_add z,
  show m*(i+4)=i*m+4*m by ring,pow_add y,mul_pow (y^i),←pow_mul y]
 ac_rfl
variable{J₀ a₀:F}
theorem base_fee(hj:v J₀≤U^c*V^j)(ha:v a₀≤U^a*V^b)(m L:ℕ):
  v (unit J₀ a₀ m L)≤U^hor m c a L*V^(m*j+b*(L+1)):=by
 rw[unit,map_mul,map_pow,map_pow]
 apply(mul_le_mul' (pow_le_pow_left₀ zero_le hj _) (pow_le_pow_left₀ zero_le ha _)).trans
 rw[mul_pow,mul_pow,←pow_mul U,←pow_mul V,←pow_mul U,←pow_mul V,
  hor,mul_comm c m,mul_comm j m,pow_add U,pow_add V]
 exact le_of_eq (by ac_rfl)
theorem fixed(hv:1≤V)(hj:v J₀≤U^c*V^j)(ha:v a₀≤U^a*V^b)(m L:ℕ):
  v (unit J₀ a₀ m L)≤U^hor m c a L*V^ver m j b L:=
 (base_fee hj ha m L).trans (mul_le_mul' le_rfl (pow_le_pow_right₀ hv
  (by unfold ver;rw[Nat.mul_succ m j];omega)))
theorem low(hj:v J₀≤U^c*V^j)(ha:v a₀≤U^a*V^b)
  (hx:v x≤U*V^i)(m L:ℕ):
  v x^m*v (unit J₀ a₀ m L)^i≤U^m*(U^hor m c a L*V^ver m j b L)^i:=by
 apply(mul_le_mul' (pow_le_pow_left₀ zero_le hx _)
  (pow_le_pow_left₀ zero_le (base_fee hj ha m L) _)).trans
 refine le_of_eq ?_
 have he:ver m j b L=m+(m*j+b*(L+1)):=by unfold ver;ring
 rw[he,pow_add V m,mul_pow,mul_pow,mul_pow,mul_pow,pow_right_comm V i m]
 simp only[mul_assoc,mul_comm,mul_left_comm]
theorem advance(hj:v J₀≤U^c*V^j)(ha:v a₀≤U^a*V^b)
  (h:v (J₀^i*x)^m*v a₀^(L+(L+1)*i) ≤
    U^(m*(1+c*i)+a*(L+(L+1)*i))*V^(m*(4+(j+1)*i)+b*(L+(L+1)*i))):
  v x^m*v (unit J₀ a₀ m L)^(i+4) ≤
    U^m*(U^hor m c a L*V^ver m j b L)^(i+4):=by
 rw[unit,map_mul,map_pow,map_pow,regroup,←map_pow,←map_mul]
 apply(mul_le_mul' h (mul_le_mul' (pow_le_pow_left₀ zero_le hj (4*m))
  (pow_le_pow_left₀ zero_le ha (3*L+4)))).trans
 refine le_of_eq ?_
 rw[mul_pow (U^c),mul_pow (U^a),mul_mul_mul_comm ((U^c)^(4*m))]
 rw[←pow_mul U,←pow_mul V,←pow_mul U,←pow_mul V,←pow_add U,←pow_add V,
  mul_mul_mul_comm,←pow_add U,←pow_add V]
 rw[mul_pow,←mul_assoc (U^m),←pow_mul U,←pow_mul V,←pow_add U]
 congr 2<;>simp only[hor,ver]<;>ring
/-- Convert the valuation estimate for W into one price per raw index.
The leading coefficient and J are used as multipliers, never differentiated. -/
theorem raw{g:F}
  (hw:δ^[4] g=W)
  (hj:v J₀≤U^c*V^j)(ha:v a₀≤U^a*V^b)
  (hlo:∀k<4,v (δ^[k] g)≤U*V^k)
  (hhi:∀i≤N,v (J₀^i*δ^[i] W)^(r*L)*v a₀^(L+(L+1)*i) ≤
    U^(r*L*(1+c*i)+a*(L+(L+1)*i))*V^(r*L*(4+(j+1)*i)+b*(L+(L+1)*i))):
  ∀k≤N+4,v (δ^[k] g)^(r*L)*v (unit J₀ a₀ (r*L) L)^k ≤
    U^(r*L)*(U^hor (r*L) c a L*V^ver (r*L) j b L)^k:=by
 intro k hk
 rcases lt_or_ge k 4 with h|h
 · exact low hj ha (hlo k h) (r*L) L
 let i:=k-4
 have he:k=i+4:=by unfold i;omega
 rw[he,Function.iterate_add_apply,hw]
 exact advance hj ha (hhi i (by omega))
end Balance
theorem Jets.paid{H W₀ K₀:Γ}(h:Jets φ δ p e n x)
  (hc:∀a:E,v (φ (MvPolynomial.C a))≤1)
  (hW:1≤W₀)(hfee:K₀≤H)
  (hjet:∀i≤n,v (δ^[i] (φ (MvPolynomial.X 0)))^m*K₀^i≤W₀*H^i):
  v x^m*K₀^e≤W₀^p*H^e:=by
 induction h with
 | coeff a=>
  simpa using pow_le_pow_left₀ zero_le (hc a) m
 | raw i=>simpa using hjet i le_rfl
 | @sub p e n x y hx hy ih iq=>
  have hs:=mul_le_mul' (pow_le_pow_left₀ zero_le (v.map_sub x y) m) (le_refl (K₀^e))
  rcases le_total (v x) (v y) with hs'|hs'
  · rw[max_eq_right hs'] at hs
    exact hs.trans (iq hjet)
  rw[max_eq_left hs'] at hs
  exact hs.trans (ih hjet)
 | @mul p e i j n x y hx hy ih iq=>
  rw[map_mul,mul_pow,pow_add,pow_add,pow_add,mul_mul_mul_comm,
   mul_mul_mul_comm (W₀^p)]
  exact mul_le_mul' (ih hjet) (iq hjet)
 | @mono p e n p' e' n' x hx hp he hn ih=>
  obtain⟨d,rfl⟩:=Nat.exists_eq_add_of_le he
  rw[pow_add,pow_add,←mul_assoc,←mul_assoc (W₀^p')]
  exact(mul_le_mul' (ih (fun i hi=>hjet i (hi.trans hn)))
   (pow_le_pow_left₀ zero_le hfee d)).trans
   (mul_le_mul' (mul_le_mul' (pow_le_pow_right₀ hW hp) le_rfl) le_rfl)
/-- Raw index bounds and the cost of one copy of the multiplier P. -/
def Meter(φ:Poly E →+* F)(δ:Derivation ℤ F F)
  (P:Poly E)(m a b n:ℕ):Prop:=
 ∀(Γ:Type) [LinearOrderedCommGroupWithZero Γ] (v:Valuation F Γ) (U V:Γ),
  (∀c,v (φ (MvPolynomial.C c))≤1)→1≤U→1≤V →
  (∀i:J,v (φ (MvPolynomial.X i))≤U*V^i.val) →
  v (φ P)≤U^a*V^b ∧
  ∀i≤n,v (δ^[i] (φ (MvPolynomial.X 0)))^m*v (φ P)^i ≤
   U^m*(U^a*V^b)^i
theorem Balance.meter{J₀ a₀:Poly E}
  (hw:δ^[4] (φ (MvPolynomial.X 0))=W)
  (hy:∀i:J,δ^[i.val] (φ (MvPolynomial.X 0))=φ (MvPolynomial.X i))
  (h:∀(Γ:Type)[LinearOrderedCommGroupWithZero Γ](v:Valuation F Γ)(U V:Γ),
   (∀c,v (φ (MvPolynomial.C c))≤1)→1≤U→1≤V →
   (∀i:J,v (φ (MvPolynomial.X i))≤U*V^i.val) →
   v (φ J₀)≤U^c*V^j∧v (φ a₀)≤U^a*V^b ∧
   ∀i≤N,v ((φ J₀)^i*δ^[i] W)^(r*L)*v (φ a₀)^(L+(L+1)*i) ≤
    U^(r*L*(1+c*i)+a*(L+(L+1)*i))*V^(r*L*(4+(j+1)*i)+b*(L+(L+1)*i))):
  Meter φ δ (J₀^(r*L)*a₀^(L+1)) (r*L)
   (Balance.hor (r*L) c a L) (Balance.ver (r*L) j b L) (N+4):=by
 intro Γ _ v U V hc hu hv hY
 obtain⟨hJ,ha,hhi⟩:=h Γ v U V hc hu hv hY
 have hlo (k:ℕ) (hk:k<4):
   v (δ^[k] (φ (MvPolynomial.X 0)))≤U*V^k:=by
  have h₀:=hY ⟨k,hk⟩
  rwa[←hy] at h₀
 have he:φ (J₀^(r*L)*a₀^(L+1))=Balance.unit (φ J₀) (φ a₀) (r*L) L:=by
  rw[map_mul,map_pow,map_pow,Balance.unit]
 rw[he]
 exact⟨Balance.fixed hv hJ ha _ _,Balance.raw hw hJ ha hlo hhi⟩
theorem Row.receipt{G:Ideal (Poly E)}{D d:ℕ}
  (h:Row φ M δ p e n f)
  (hS:B.S=fun _=>1)(hT:B.T=Fin.val)(hk:RingHom.ker φ=G)
  (meter:Meter φ δ P m a b N)(hn:n≤N)
  (ha:(m*p+a*e)*D≤B.a*d)(hb:(b*e)*D≤B.b*d):
  Clear B G ((f^m*P^e)^D) (((M.D^e)^m)^D) d:=by
 obtain⟨x,hx,he⟩:=h
 apply clear_of_pair (y:=x^m*φ P^e) hS hT hk _ ha hb
 · intro Γ _ v U V hc hu hv hY
   have⟨hcost,raw⟩:=meter Γ v U V hc hu hv hY
   have hh:=hx.paid hc (one_le_pow₀ (n:=m) hu) hcost
    (fun i hi=>raw i (hi.trans hn))
   rw[map_mul,map_pow,map_pow]
   rwa[mul_pow (U^a),←mul_assoc,←pow_mul,←pow_mul,←pow_mul,←pow_add] at hh
 · rw[map_pow,map_pow,map_mul,map_pow,map_pow,he,mul_pow,mul_assoc]
end Aster71.Integral19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Integral19
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{ι:Type}{T:Finset ι}{j:ι→J→E}{P G:Ideal (Poly E)}
  {f A:Poly E}{M:Motion E J}{δ:Derivation ℤ F F}{d:Derivation ℤ E E}
  {a b m N t p e n r l s v:ℕ}{u w:ℚ}
/-- Simultaneous costs of total degree and index, before rounding.
Here u is the price allowed on the next stratum, w is the current price. -/
def Pay(B:Box J)(m a b p e t:ℕ)(u w:ℚ):Prop:=
 u*((m*p+a*e:ℕ):ℚ)<(B.a:ℚ)*(((t*m:ℕ):ℚ)*w) ∧
 u*((b*e:ℕ):ℚ)<(B.b:ℚ)*(((t*m:ℕ):ℚ)*w)
theorem Pay.mono{e':ℕ}(h:Pay B m a b p e t u w)(hu:0≤u)(he:e'≤e):
  Pay B m a b p e' t u w:=by
 exact⟨(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
  (Nat.add_le_add_left (Nat.mul_le_mul_left a he) _)) hu).trans_lt h.1,
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mul_le_mul_left b he)) hu).trans_lt h.2⟩
theorem Pay.clear(h:Pay B m a b p e t u w)(hs:Speeds B l s v):
  ∃D z:ℕ,0<D∧(m*p+a*e)*D≤B.a*z∧(b*e)*D≤B.b*z ∧
   u*z<((t*m*D:ℕ):ℚ)*w:=by
 have h₁:0<B.a:=(Nat.mul_pos hs.pos hs.ordinary).trans_le hs.horizontal
 have h₂:0<B.b:=(Nat.mul_pos hs.pos hs.index).trans_le hs.vertical
 refine⟨B.a*B.b,max ((m*p+a*e)*B.b) ((b*e)*B.a),Nat.mul_pos h₁ h₂,?_,?_,?_⟩
 · rw[show(m*p+a*e)*(B.a*B.b)=B.a*((m*p+a*e)*B.b) by ring]
   exact Nat.mul_le_mul_left _ (le_max_left _ _)
 · rw[show b*e*(B.a*B.b)=B.b*(b*e*B.a) by ring]
   exact Nat.mul_le_mul_left _ (le_max_right _ _)
 rcases le_total ((m*p+a*e)*B.b) ((b*e)*B.a) with h'|h'
 · rw[max_eq_right h']
   convert mul_lt_mul_of_pos_right h.2 (Nat.cast_pos.mpr h₁:(0:ℚ)<B.a) using 1 <;>
    push_cast<;>ring
 · rw[max_eq_left h']
   convert mul_lt_mul_of_pos_right h.1 (Nat.cast_pos.mpr h₂:(0:ℚ)<B.b) using 1 <;>
    push_cast<;>ring
theorem mask_nonzero{D:ℕ}(hp:P.IsPrime)(hf:f∉P)(hA:A∉P):
  (f^m*A^e)^D∉P:=by
 intro h
 exact(hp.mem_or_mem (hp.mem_of_pow_mem _ h)).elim
  (fun h'=>hf (hp.mem_of_pow_mem _ h')) (fun h'=>hA (hp.mem_of_pow_mem _ h'))
theorem denominator_nonzero{D:ℕ}(hp:P.IsPrime)(hA:A∉P):
  ((A^e)^m)^D∉P:=
 fun h=>hA (hp.mem_of_pow_mem _ (hp.mem_of_pow_mem _ (hp.mem_of_pow_mem _ h)))
theorem mask_site{D:ℕ}{x:J→E}(hf:f∈thick x t):
  (f^m*A^e)^D∈thick x (t*m*D):=by
 rw[thick_eq_pow,pow_mul,pow_mul]
 rw[thick_eq_pow] at hf
 exact Ideal.pow_mem_pow (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hf _)) _
theorem denominator_site{D:ℕ}{x:J→E}(hA:eval x A≠0):
  eval x (((A^e)^m)^D)≠0:=by
 simp only[map_pow]
 exact pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero _ hA))
theorem Row.surface(h:Row φ M δ p e n f)(hs:Speeds B l s v)
  (hk:RingHom.ker φ=G)(meter:Meter φ δ A m a b N)(hm:0< m)(hn:n≤N)
  (hp:G.IsPrime)(hd:dim G=2)(h₁:f∉G)(h₂:M.D∉G)(h₃:A∉G)
  (ht:0<t)(hf:∀z∈T,f∈thick (j z) t)
  (hreg:∀z∈T,M.Regular d (j z))(hu:0≤u)(hcost:Pay B m a b p e t u w)
  (hcurve:RateCap (B.chart E) G T j (fun _=>1) 1 u):
  Cap (load G T j (fun _=>1)) 2 (w*coeff (B.chart E) G 2):=by
 obtain⟨D,z,hD,ha,hb,hprice⟩:=hcost.clear hs
 have hc:=h.receipt hs.first hs.second hk meter hn ha hb
 exact hc.surface hp hd (mask_nonzero hp h₁ h₃) (denominator_nonzero hp h₂)
  (Nat.mul_pos (Nat.mul_pos ht hm) hD) (fun x hx=>mask_site (hf x hx))
  (fun x hx=>denominator_site (hreg x hx).unit) hu hprice hcurve
theorem Row.force(h:Row φ M δ p e n f)(hs:Speeds B l s v)
  (hk:RingHom.ker φ=G)(meter:Meter φ δ A m a b N)(hm:0< m)(hn:n≤N)
  (hle:G≤P)(hp:P.IsPrime)(hd:dim P=1)(h₂:M.D∉P)(h₃:A∉P)
  (ht:0<t)(hf:∀z∈T,f∈thick (j z) t)
  (hreg:∀z∈T,M.Regular d (j z))(hj:Set.InjOn j (T:Set ι))
  (hcost:Pay B m a b p e t 1 u)
  (hex:¬ Cap (load P T j (fun _=>1)) 1 (u*coeff (B.chart E) P 1)):
  f∈P:=by
 by_contra hne
 obtain⟨D,z,hD,ha,hb,hprice⟩:=hcost.clear hs
 rw[one_mul] at hprice
 have hc:=h.receipt hs.first hs.second hk meter hn ha hb
 exact hex (hc.curve hle hp hd (mask_nonzero hp hne h₃) (denominator_nonzero hp h₂)
  (Nat.mul_pos (Nat.mul_pos ht hm) hD) (fun x hx=>mask_site (hf x hx))
  (fun x hx=>denominator_site (hreg x hx).unit) hj hprice)
theorem expensive_avoids{k:ℕ}
  (hd:dim P=k)(hu:0≤u)
  (hex:¬ Cap (load P T j (fun _=>1)) k (u*coeff (B.chart E) P k))
  (hA:∀z∈T,eval (j z) A≠0):A∉P:=by
 intro ha
 have hm:incident P T j= ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z h
  obtain⟨hz,hz'⟩:=mem_incident.mp h
  apply hA z hz
  simpa only[aeval_eq_eval] using hz' A ha
 apply hex
 rw[←load_incident P,hm]
 exact load_unit hd (by rw[card_empty,Nat.cast_zero];exact hu)
/-- The coefficient used to obtain the valuation bound on the surface may be
changed on a curve. Only its residue at the generic point must be nonzero. -/
def CurveFunds(B:Box J)(φ:Poly E →+* F)(δ:Derivation ℤ F F)(P:Ideal (Poly E))
  (p e n t r:ℕ)(u:ℚ):Prop:=
 ∃(A:Poly E) (m a b N:ℕ),A∉P∧0< m∧n+(r-1)≤N ∧
  Meter φ δ A m a b N∧Pay B m a b p (e+(r-1)) t 1 u
theorem Row.still(h:Row φ M δ p e n f)(hs:Speeds B l s v)
  (hk:RingHom.ker φ=G)(path:Journey φ d δ M)
  (hle:G≤P)(hp:P.IsPrime)(hd:dim P=1)
  (ht:0<t)(hf:∀z∈T,f∈thick (j z) t)
  (hreg:∀z∈T,M.Regular d (j z))(hj:Set.InjOn j (T:Set ι))(hu:0≤u)
  (hex:¬ Cap (load P T j (fun _=>1)) 1 (u*coeff (B.chart E) P 1))
  (paid:CurveFunds B φ δ P p e n t r u):
  Still (M.differential d) P r f:=by
 obtain⟨A,m,a,b,N,h₃,hm,hn,meter,hcost⟩:=paid
 have h₂:=expensive_avoids hd hu hex (fun z hz=>(hreg z hz).unit)
 apply still_of_tower (ρ:=M.R) (e:=e)
 intro i hi
 exact(h.persist path i).force hs hk meter hm (by omega) hle hp hd h₂ h₃ ht
  (fun z hz=>tower_mem (Tangent.thickened (hreg z hz).velocity t) (hf z hz) _ _ _)
  hreg hj (hcost.mono (by decide) (by omega)) hex
def SurfaceFunds(B:Box J)(φ:Poly E →+* F)(δ:Derivation ℤ F F)(G:Ideal (Poly E))
  (p e n t:ℕ)(u w:ℚ):Prop:=
 ∃(A:Poly E) (m a b N:ℕ),A∉G∧0< m∧n≤N ∧
  Meter φ δ A m a b N∧Pay B m a b p e t u w
def Funds(B:Box J)(φ:Poly E →+* F)(δ:Derivation ℤ F F)(G:Ideal (Poly E))
  (T:Finset ι)(j:ι→J→E)(p e n t r:ℕ)(u w:ℚ):Prop:=
 SurfaceFunds B φ δ G p e n t u w ∧
 ∀P,G≤P→Ideal.IsPrime P→dim P=1 →
   (¬ Cap (load P T j (fun _=>1)) 1 (u*coeff (B.chart E) P 1)) →
   CurveFunds B φ δ P p e n t r u
theorem Funds.of_unit(meter:Meter φ δ A m a b N)(hm:0< m)(hn:n+(r-1)≤N)
  (h₃:A∉G)(hA:∀z∈T,eval (j z) A≠0)(hu:0≤u)
  (h₁:Pay B m a b p e t u w)(h₂:Pay B m a b p (e+(r-1)) t 1 u):
  Funds B φ δ G T j p e n t r u w:=
 ⟨⟨A,m,a,b,N,h₃,hm,by omega,meter,h₁⟩,
  fun _ _ _ hd hex=>⟨A,m,a,b,N,expensive_avoids hd hu hex hA,hm,hn,meter,h₂⟩⟩
variable{T₀:Finset Koala73.Protocol.K}{j₀:Koala73.Protocol.K→J→E}{ρ:ℕ}
theorem Row.trace(h:Row φ M δ p e n f)(hs:Speeds B l s v)
  (hk:RingHom.ker φ=G)(path:Journey φ d δ M)(hp:G.IsPrime)(hd:dim G=2)
  (hne:f∉G)(ht:0<t)(hf:∀z∈T₀,f∈thick (j₀ z) t)
  (hreg:∀z∈T₀,M.Regular d (j₀ z))(hj:Set.InjOn j₀ (T₀:Set Koala73.Protocol.K))
  (hρ:(ρ:ℚ)/l≤u)(hw:0≤w)
  (paid:Funds B φ δ G T₀ j₀ p e n t r u w)
  (hex:¬ Cap (load G T₀ j₀ (fun _=>1)) 2 (w*coeff (B.chart E) G 2)):
  ∃P,G≤P∧Trace B P (incident P T₀ j₀) j₀ l s v ρ∧Still (M.differential d) P r f:=by
 have hu:0≤u:=(show(0:ℚ)≤ρ/(l:ℚ) by positivity).trans hρ
 obtain⟨⟨A,m,a,b,N,h₃,hm,hn,meter,hcost⟩,fees⟩:=paid
 have h₂:=expensive_avoids hd hw hex (fun z hz=>(hreg z hz).unit)
 have bad:¬ RateCap (B.chart E) G T₀ j₀ (fun _=>1) 1 u:=
  fun h'=>hex (h.surface hs hk meter hm hn hp hd hne h₂ h₃ ht hf hreg hu hcost h')
 unfold RateCap at bad
 push Not at bad
 obtain⟨P,hle,hq,h₁,heavy⟩:=bad
 refine⟨P,hle,⟨hq,h₁,hs,hj.mono incident_sub,fun z hz=>(mem_incident.mp hz).2,?_⟩,
  h.still hs hk path hle hq h₁ ht hf hreg hj hu heavy (fees P hle hq h₁ heavy)⟩
 rw[load_incident]
 intro ht'
 exact heavy (cap_mono ht' (fun _=>le_rfl)
  (mul_le_mul_of_nonneg_right hρ (coeff_nonneg h₁.le)))
theorem Journey.cut{fam:Family}{i:J}{ι₀:Koala73.Protocol.K →+* E}{z:E}{x k:ℕ}
  (path:Journey φ d δ M)(hs:Speeds B l s v)(hk:RingHom.ker φ=G)
  (hp:G.IsPrime)(hd:dim G=2)(basis:fam.MidBasis)(hb:basis.d≤x)
  (ht:18875<x)(hk':2*x≤k)
  (hne:M.mid_check d basis ι₀ z k x∉G)
  (hreg:∀y∈T₀,M.Regular d (j₀ y))(hj:JetData fam ι₀ z d j₀ T₀ i k)
  (hρ:(ρ:ℚ)/l≤u)(hw:0≤w)
  (paid:Funds B φ δ G T₀ j₀ (2*x) (x*x-basis.d*basis.d) (2*x-1) (x-18875) r u w)
  (hex:¬ Cap (load G T₀ j₀ (fun _=>1)) 2 (w*coeff (B.chart E) G 2)):
  ∃P,G≤P∧Trace B P (incident P T₀ j₀) j₀ l s v ρ ∧
   Still (M.differential d) P r (M.mid_check d basis ι₀ z k x):=by
 generalize hδ:(18875:ℕ)=ε at ht paid
 exact(path.check basis ι₀ z hb hk').trace hs hk path hp hd hne (by omega:0<x-ε)
  (hj.mid_check hreg path.init basis hδ ht.le hk') hreg hj.inj hρ hw paid hex
end Aster71.Integral19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Integral19
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
open Aster71.Ascent.Jet
variable{Γ:Type} [LinearOrderedCommGroupWithZero Γ]{v:Valuation F Γ}
  {M:Motion E J}{δ:Derivation ℤ F F}{d:Derivation ℤ E E}
  {U V:Γ}{ys:ℕ→F}{a b N:ℕ}{p:Poly E}
theorem Journey.const_iter(h:Journey φ d δ M)(i:ℕ)(x:E):
  δ^[i] (φ (MvPolynomial.C x))=φ (MvPolynomial.C (d^[i] x)):=by
 induction i with
 | zero=>rfl
 | succ i ih=>
  rw[Function.iterate_succ_apply',ih,h.source,Function.iterate_succ_apply']
/-- Joint use of the two WeightCap hypotheses. A separate expansion for
each coordinate would generally fail to deliver the mixed scale. -/
theorem Journey.recipe(h:Journey φ d δ M)(hy:∀i:J,ys i.val=φ (MvPolynomial.X i))
  (hc:∀c,v (φ (MvPolynomial.C c))≤1)(hu:1≤U)(hv:1≤V)
  (ha:WeightCap (fun _=>1) a p)(hb:WeightCap Fin.val b p):
  Recipe δ v ys U V N (φ p) (U^a*V^b):=by
 rw[p.as_sum,map_sum]
 apply Recipe.sum
 intro e he
 rw[MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),map_mul,map_prod]
 have h₀:Recipe δ v ys U V N (φ (MvPolynomial.C (p.coeff e))) 1:=by
  apply Recipe.const
  intro i _
  rw[h.const_iter]
  exact hc _
 have h₁:Recipe δ v ys U V N (∏i,φ (MvPolynomial.X i^e i))
   (∏i,(U*V^i.val)^(e i)):=by
  apply Recipe.prod
  intro i _
  rw[map_pow,←hy i]
  exact(Recipe.letter i.isLt).pow _
 refine(h₀.mul h₁).expand ?_
 have a':=ha e he
 have b':=hb e he
 rw[Finsupp.weight_eq_sum] at a' b'
 simp only[nsmul_eq_mul,mul_one] at a' b'
 simp only[one_mul,mul_pow,←pow_mul,prod_mul_distrib,prod_pow_eq_pow_sum]
 apply mul_le_mul' (pow_le_pow_right₀ hu a') (pow_le_pow_right₀ hv _)
 simpa only[Nat.mul_comm,Nat.cast_id] using b'
def trajectory(φ:Poly E →+* F)(δ:Derivation ℤ F F)(i:ℕ):=
 δ^[i] (φ (MvPolynomial.X 0))
theorem trajectory.step(φ:Poly E →+* F)(δ:Derivation ℤ F F)(i:ℕ):
  δ (trajectory φ δ i)=trajectory φ δ (i+1):=by
 rw[trajectory,trajectory,Function.iterate_succ_apply']
def Coordinates(φ:Poly E →+* F)(δ:Derivation ℤ F F):Prop:=
 ∀i:J,trajectory φ δ i.val=φ (MvPolynomial.X i)
def Costs(p:Poly E)(a b:ℕ):Prop:=
 WeightCap (fun _=>1) a p∧WeightCap Fin.val b p
theorem Costs.recipe(cost:Costs p a b)
  (h:Journey φ d δ M)(hy:Coordinates φ δ)
  (hc:∀c,v (φ (MvPolynomial.C c))≤1)(hu:1≤U)(hv:1≤V):
  Recipe δ v (trajectory φ δ) U V N (φ p) (U^a*V^b):=
 h.recipe hy hc hu hv cost.1 cost.2
variable{G C₀ A:Poly E}{F₀ f:ℕ→ Poly E}{c j q r h L:ℕ}
/-- Polynomial data before choosing a valuation. For an original relation
of bidegree (n,w), use a=n−q and b=w−4q. -/
structure PairLaw(φ:Poly E →+* F) (δ:Derivation ℤ F F) (G C₀ A:Poly E)
  (F₀ f:ℕ→ Poly E)(c j a b N h q r:ℕ):Prop where
 coords:Coordinates φ δ
 order:0<h
 upto:h≤N
 roots:0<r
 degree:r≤q
 lead:φ G≠0
 usable:φ A≠0
 ode:φ G*δ^[h] (trajectory φ δ 4) =
  φ C₀ + ∑i∈range h,φ (F₀ i)*δ^[i] (trajectory φ δ 4)
 gap:φ A*(trajectory φ δ 4)^q =
  ∑i∈range (q-r+1),φ (f i)*(trajectory φ δ 4)^i
 g:Costs G c j
 source:Costs C₀ (c+1) (j+4+h)
 lower:∀i<h,Costs (F₀ i) c (j+(h-i))
 first:Costs A a b
 rest:∀i≤q-r,Costs (f i) (a+(q-i)) (b+4*(q-i))
theorem PairLaw.law(s:PairLaw φ δ G C₀ A F₀ f c j a b N h q r)
  (path:Journey φ d δ M)(hc:∀k,v (φ (MvPolynomial.C k))≤1)
  (hu:1≤U)(hv:1≤V)
  (hy:∀i:J,v (φ (MvPolynomial.X i))≤U*V^i.val):
  Aster71.Ascent.Jet.Law δ v (trajectory φ δ) U V (U^c*V^j) (U^a*V^b)
   (φ G) (φ C₀) (φ A) (φ ∘ F₀) (φ ∘ f) N h q r:=by
 refine⟨hu,hv,?_,fun i _=>trajectory.step _ _ i,s.order,s.upto,s.roots,s.degree,
  s.lead,s.usable,s.ode,s.gap,s.g.recipe path s.coords hc hu hv,?_,?_,
  s.first.recipe path s.coords hc hu hv,?_⟩
 · intro i hi
   have h₀:=hy ⟨i,hi⟩
   rwa[←s.coords] at h₀
 · rw[mul_mul_mul_comm,←pow_succ,←pow_add,mul_assoc,←pow_add]
   exact s.source.recipe path s.coords hc hu hv
 · intro i hi
   rw[mul_assoc,←pow_add]
   exact(s.lower i hi).recipe path s.coords hc hu hv
 intro i hi
 rw[mul_pow,mul_mul_mul_comm,←pow_add,←pow_mul,←pow_add]
 exact(s.rest i hi).recipe path s.coords hc hu hv
variable{char:ℕ} [CharP F char]
theorem PairLaw.meter(s:PairLaw φ δ G C₀ A F₀ f c j a b N h q r)
  (path:Journey φ d δ M)(hchar:N<char)(enough:h*L*r+(h-1)*q≤N):
  Meter φ δ (G^(r*L)*A^(L+1)) (r*L) (Balance.hor (r*L) c a L)
   (Balance.ver (r*L) j b L) (N+4):=by
 apply Balance.meter (W:=trajectory φ δ 4) rfl s.coords
 intro Γ _ v U V hc hu hv hy
 have hh:=s.law path hc hu hv hy
 exact⟨hh.g.first hh.initial,hh.first.first hh.initial,hh.bidegree hchar enough⟩
variable{ι:Type}{T:Finset ι}{j₀:ι→J→E}{I:Ideal (Poly E)}
  {p₀ e n t ℓ:ℕ}{u w:ℚ}
end Aster71.Integral19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Integral19
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{Γ:Type} [LinearOrderedCommGroupWithZero Γ]
  {v:Valuation F Γ}{U V:Γ}{x y z W:F}{i a b c j h L N q r k:ℕ}
  {M:Motion E J}{δ:Derivation ℤ F F}{d:Derivation ℤ E E}
variable{I:Ideal (Poly E)}{R:Pole.Driver E}{Q:Poly E}
/-- The established Orbit machinery extends a tangent polynomial
derivation to the function field. -/
theorem of_orbit(o:Orbit φ M d δ)(h₀:M.value=0):Journey φ d δ M:=
 ⟨h₀,o.base,o.coeff,o.rate.symm⟩
theorem field_char{p:ℕ} [CharP E p](hp:p≠0)(φ:Poly E →+* F):CharP F p:=
 CharP.of_ringHom_of_ne_zero (φ.comp MvPolynomial.C) p hp
theorem coordinates_of_velocity(o:Orbit φ M d δ)
  (hc:∀i:J,i<3→φ (M.v i)=φ M.D*φ (after 3 i)):
  Coordinates φ δ:=by
 have h (i:J) (hi:i<3):δ (φ (MvPolynomial.X i))=φ (after 3 i):=by
  apply mul_left_cancel₀ o.denom
  rw[←o.coeff,Motion.differential,dr_X,hc i hi]
 intro i
 have h₁:trajectory φ δ 1=φ (MvPolynomial.X 1):=h 0 (by decide)
 have h₂:trajectory φ δ 2=φ (MvPolynomial.X 2):=by
  rw[←trajectory.step _ _ 1,h₁]
  exact h 1 (by decide)
 have h₃:trajectory φ δ 3=φ (MvPolynomial.X 3):=by
  rw[←trajectory.step _ _ 2,h₂]
  exact h 2 (by decide)
 fin_cases i
 · rfl
 · exact h₁
 · exact h₂
 · exact h₃
end Aster71.Integral19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Integral19
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{Γ:Type} [LinearOrderedCommGroupWithZero Γ]
  {v:Valuation F Γ}{U V:Γ}{x y z W:F}{i a b c j h L N q r k:ℕ}
  {M:Motion E J}{δ:Derivation ℤ F F}{d:Derivation ℤ E E}
namespace ExactFee
/-- The four missing initial steps pay for the extra `i/L` in the
Taylor bound, as long as the actual derivative order satisfies i ≤ 3L.
The Taylor cut-off N may be arbitrarily larger. -/
theorem regroup(x y z:Γ)(r L:ℕ)(hi:i≤3*L):
  (x^r*(y^r*z)^(i+4))^L =
   ((y^i*x)^(r*L)*z^(L+(L+1)*i))*(y^(4*(r*L))*z^(3*L-i)):=by
 rw[mul_pow,←pow_mul,←pow_mul,mul_pow,←pow_mul,
  show r*((i+4)*L)=i*(r*L)+4*(r*L) by ring,
  show(i+4)*L=L+(L+1)*i+(3*L-i) by nlinarith [Nat.sub_add_cancel hi],
  pow_add z,
  pow_add y,mul_pow (y^i),←pow_mul]
 ac_rfl
theorem advance(hj:v y≤U^c*V^j)(ha:v z≤U^a*V^b)
  (hL:0<L)(hi:i≤3*L)
  (h:v (y^i*x)^(r*L)*v z^(L+(L+1)*i) ≤
    U^(r*L*(1+c*i)+a*(L+(L+1)*i))*V^(r*L*(4+(j+1)*i)+b*(L+(L+1)*i))):
  v x^r*v (y^r*z)^(i+4)≤U^r*(U^(r*c+a)*V^(r*(j+1)+b))^(i+4):=by
 apply le_of_pow_le_pow_left₀ hL.ne' zero_le
 rw[map_mul,map_pow,regroup _ _ _ _ _ hi,←map_pow,←map_mul]
 apply(mul_le_mul' h (mul_le_mul' (pow_le_pow_left₀ zero_le hj (4*(r*L)))
  (pow_le_pow_left₀ zero_le ha (3*L-i)))).trans
 refine le_of_eq ?_
 rw[mul_pow (U^c),mul_pow (U^a),mul_mul_mul_comm ((U^c)^(4*(r*L)))]
 rw[←pow_mul U,←pow_mul V,←pow_mul U,←pow_mul V,←pow_add U,←pow_add V,
  mul_mul_mul_comm,←pow_add U,←pow_add V]
 rw[mul_pow _ _ L,←pow_mul,←pow_mul,mul_pow,←mul_assoc (U^(r*L)),←pow_mul U,←pow_mul V,←pow_add U]
 congr 2
 · nlinarith only[congrArg (fun x=>a*x) (Nat.sub_add_cancel hi)]
 · nlinarith only[congrArg (fun x=>b*x) (Nat.sub_add_cancel hi)]
theorem raw{g:F}
  (hw:δ^[4] g=W)(hL:0<L)
  (hj:v y≤U^c*V^j)(ha:v z≤U^a*V^b)
  (hlo:∀k<4,v (δ^[k] g)≤U*V^k)
  (hhi:∀i≤N,v (y^i*δ^[i] W)^(r*L)*v z^(L+(L+1)*i) ≤
    U^(r*L*(1+c*i)+a*(L+(L+1)*i))*V^(r*L*(4+(j+1)*i)+b*(L+(L+1)*i))):
  ∀k≤ min N (3*L)+4,v (δ^[k] g)^r*v (y^r*z)^k ≤
    U^r*(U^(r*c+a)*V^(r*(j+1)+b))^k:=by
 intro k hk
 rcases lt_or_ge k 4 with h|h
 · simpa only[Balance.unit,Balance.hor,Balance.ver,Nat.zero_add,pow_one,Nat.mul_one]
    using Balance.low hj ha (hlo k h) r 0
 let i:=k-4
 have he:k=i+4:=by unfold i;omega
 rw[he,Function.iterate_add_apply,hw]
 exact advance hj ha hL (by omega) (hhi i (by omega))
end ExactFee
variable{G C₀ A:Poly E}{F₀ f:ℕ→ Poly E}{char:ℕ} [CharP F char]
  {ι:Type}{T:Finset ι}{j₀:ι→J→E}{I:Ideal (Poly E)}
  {p₀ e n t ℓ:ℕ}{u w:ℚ}
theorem PairLaw.exact_meter(s:PairLaw φ δ G C₀ A F₀ f c j a b N h q r)
  (path:Journey φ d δ M)(hchar:N<char)(hL:0<L)(enough:h*L*r+(h-1)*q≤N):
  Meter φ δ (G^r*A) r (r*c+a) (r*(j+1)+b) (min N (3*L)+4):=by
 intro Γ _ v U V hc hu hv hy
 have hh:=s.law path hc hu hv hy
 have hj:=hh.g.first hh.initial
 have ha:=hh.first.first hh.initial
 rw[map_mul,map_pow]
 constructor
 · simpa only[Balance.unit,Balance.hor,Balance.ver,Nat.zero_add,pow_one,Nat.mul_one,
    map_mul,map_pow] using Balance.fixed hv hj ha r 0
 exact ExactFee.raw (W:=trajectory φ δ 4) rfl hL hj ha hh.initial (hh.bidegree hchar enough)
theorem row_horizon{x:ℕ}(hx:x≤37207):
  2*x-1+(540*(x-18875)-1)≤ min 2000000000 (3*3400000)+4:=by omega
end Aster71.Integral19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Integral19
open Finset Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{R:Polynomial (Poly E)}{z:F}{p a b q r i j k:ℕ}
open Polynomial
namespace Sieve
/-- One Euler operator. On degree i the multiplier is
(i−(q−k))/k, so degree q stays fixed and degree q−k disappears. -/
def step(q k:ℕ)(R:Polynomial (Poly E)):=
 Polynomial.C (MvPolynomial.C ((k:E)⁻¹)) *
  (Polynomial.X*Polynomial.derivative R-Polynomial.C (MvPolynomial.C ((q-k:ℕ):E))*R)
theorem euler(i:ℕ)(R:Polynomial (Poly E)):
  (Polynomial.X*Polynomial.derivative R).coeff i =
   MvPolynomial.C (i:E)*R.coeff i:=by
 cases i with
 | zero=>simp[coeff_X_mul_zero]
 | succ i=>
  rw[coeff_X_mul,coeff_derivative,Nat.cast_succ,map_add MvPolynomial.C,map_natCast MvPolynomial.C,map_one MvPolynomial.C,mul_comm]
theorem step_coeff(i q k:ℕ)(R:Polynomial (Poly E)):
  (step q k R).coeff i =
    MvPolynomial.C ((k:E)⁻¹*((i:E)-((q-k:ℕ):E)))*R.coeff i:=by
 rw[step,coeff_C_mul,coeff_sub,euler,coeff_C_mul,map_mul,map_sub]
 ring
theorem step_root{R:Polynomial (Poly E)}
  (h:(Polynomial.X-Polynomial.C z)^r∣R.map φ)(q k:ℕ):
  (Polynomial.X-Polynomial.C z)^(r-1)∣(step q k R).map φ:=by
 rw[step,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_mul,
  Polynomial.map_mul,←Polynomial.derivative_map]
 apply dvd_mul_of_dvd_right
 exact dvd_sub (dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd h) _)
  (dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.sub_le _ _)).trans h) _)
def lower(q:ℕ)(R:Polynomial (Poly E)):ℕ→ Polynomial (Poly E)
 | 0=>R
 | k+1=>step q (k+1) (lower q R k)
theorem lower_root(h:(Polynomial.X-Polynomial.C z)^r∣R.map φ)(q k:ℕ):
  (Polynomial.X-Polynomial.C z)^(r-k)∣(lower q R k).map φ:=by
 induction k with
 | zero=>exact h
 | succ k ih=>
  rw[lower,←Nat.sub_sub]
  exact step_root ih _ _
theorem lower_coeff(q k i:ℕ)(R:Polynomial (Poly E)):
  ∃x:E,(lower q R k).coeff i=MvPolynomial.C x*R.coeff i:=by
 induction k with
 | zero=>exact⟨1,by simp[lower]⟩
 | succ k ih=>
  obtain⟨x,hx⟩:=ih
  rw[lower,step_coeff,hx,←mul_assoc,←map_mul]
  exact⟨_,rfl⟩
theorem keeps[CharP E p](hk:k≤q)(hp:k<p)(R:Polynomial (Poly E)):
  (lower q R k).coeff q=R.coeff q:=by
 induction k with
 | zero=>rfl
 | succ k ih=>
  have hn:((k+1:ℕ):E)≠0:=by
   intro hz
   exact(Nat.not_le.mpr hp) (Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff E p _).mp hz))
  rw[lower,step_coeff,Nat.cast_sub hk,sub_sub_cancel,inv_mul_cancel₀ hn,map_one,one_mul,
   ih (by omega) (by omega)]
theorem gap(hq:q-k≤ i)(hi:i<q)(R:Polynomial (Poly E)):
  (lower q R k).coeff i=0:=by
 induction k with
 | zero=>omega
 | succ k ih=>
  rw[lower,step_coeff]
  by_cases hh:q-k≤ i
  · rw[ih hh,mul_zero]
  have he:q-(k+1)=i:=by omega
  rw[he,sub_self,mul_zero,map_zero,zero_mul]
theorem degree(hq:(R.map φ).natDegree=q)(k:ℕ):
  ((lower q R k).map φ).natDegree≤q:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro i hi
 obtain⟨x,hx⟩:=lower_coeff q k i R
 rw[coeff_map,hx,map_mul,←coeff_map,coeff_eq_zero_of_natDegree_lt (by omega),mul_zero]
theorem charged(h:Costs (R.coeff i) a b)(q k:ℕ):
  Costs (-(lower q R k).coeff i) a b:=by
 obtain⟨x,hx⟩:=lower_coeff q k i R
 rw[hx]
 exact⟨by simpa using ((WeightCap.const x).mul h.1).neg,
  by simpa using ((WeightCap.const x).mul h.2).neg⟩
end Sieve
/-- A root of order r gives a linear relation with a gap of exactly
r−1 missing terms. q is the actual degree over F, so coefficients above
q in the original R need not vanish as polynomials. -/
theorem gap_of_root[CharP E p](hr:0<r)(hrp:r≤p)
  (hq:(R.map φ).natDegree=q)(hlead:φ (R.coeff q)≠0)
  (hroot:(Polynomial.X-Polynomial.C z)^r∣R.map φ)
  (hcost:∀i≤q,Costs (R.coeff i) (a+(q-i)) (b+4*(q-i))):
  r≤q∧ ∃f:ℕ→ Poly E,
   φ (R.coeff q)*z^q= ∑i∈range (q-r+1),φ (f i)*z^i ∧
   ∀i≤q-r,Costs (f i) (a+(q-i)) (b+4*(q-i)):=by
 have hne:R.map φ≠0:=by
  intro h
  apply hlead
  rw[←coeff_map,h,coeff_zero]
 have hh:r≤q:=by
  have hm:=natDegree_le_of_dvd hroot hne
  rwa[natDegree_pow,natDegree_X_sub_C,mul_one,hq] at hm
 let P:=Sieve.lower q R (r-1)
 have hgap:∀i,q-r+1≤ i→i<q→ P.coeff i=0:=
  fun _ hi hj=>Sieve.gap (by omega) hj _
 have htop:P.coeff q=R.coeff q:=Sieve.keeps (p:=p) (by omega) (by omega) _
 have he:(P.map φ).eval z=0:=by
  have he':(Polynomial.X-Polynomial.C z)^(r-(r-1))∣P.map φ:=
   Sieve.lower_root hroot q _
  rw[show r-(r-1)=1 by omega,pow_one] at he'
  obtain⟨S,hS⟩:=he'
  rw[hS,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
   sub_self,zero_mul]
 have hdeg:(P.map φ).natDegree≤q:=Sieve.degree hq _
 have hsum: ∑i∈Ico (q-r+1) q,(P.map φ).coeff i*z^i=0:=
  sum_eq_zero fun i hi=>by
   rw[coeff_map,hgap i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2,map_zero,zero_mul]
 rw[eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),sum_range_succ,
  ←sum_range_add_sum_Ico _ (show q-r+1≤q by omega),hsum,add_zero,
  coeff_map _ q,htop] at he
 refine⟨hh,fun i=> -P.coeff i,?_,fun i hi=>Sieve.charged (hcost i (by omega)) q _⟩
 simp only[_root_.map_neg,neg_mul,sum_neg_distrib]
 rw[add_comm,add_eq_zero_iff_eq_neg] at he
 simpa only[coeff_map] using he
theorem actual_lead(hR:R.map φ≠0):
  φ (R.coeff (R.map φ).natDegree)≠0:=by
 rw[←coeff_map,coeff_natDegree,leadingCoeff_ne_zero]
 exact hR
end Aster71.Integral19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Integral19
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{l s v m a b p e t q k w x d A r:ℕ}
/-- After division by m, a and b are the horizontal and vertical
costs per derivative index. A bound strictly below k suffices. -/
theorem scaled_bill (hs : Speeds B l s v) (hm : 0 < m)
    (ha : a ≤ m*s) (hb : b ≤ m*v) (ht : p+e < k*t) :
    l*(m*p+a*e) < B.a*(t*m*k) ∧ l*(b*e) < B.b*(t*m*k) := by
  have step (c X₀ : ℕ) (hc : 0 < c) (hX : l*c ≤ X₀) :
      l*(m*c*(p+e)) < X₀*(t*m*k) := by
    rw [show l*(m*c*(p+e)) = (l*c*m)*(p+e) by ring]
    exact (Nat.mul_lt_mul_of_pos_left ht (Nat.mul_pos (Nat.mul_pos hs.pos hc) hm)).trans_le
      (by rw [show l*c*m*(k*t) = (l*c)*(t*m*k) by ring]
          exact Nat.mul_le_mul_right _ hX)
  constructor
  · refine lt_of_le_of_lt (Nat.mul_le_mul_left l ?_) (step s B.a hs.ordinary hs.horizontal)
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right p (Nat.le_mul_of_pos_right m hs.ordinary))
      (Nat.mul_le_mul_right e ha)
  refine lt_of_le_of_lt (Nat.mul_le_mul_left l ?_) (step v B.b hs.index hs.vertical)
  exact Nat.mul_le_mul hb (by omega)
theorem surface_bill(hl:0<l)(hq:0<q)(hw:k*q≤w)
  (h:l*x<A*(t*m*k)):
  ((q:ℚ)/l)*x<(A:ℚ)*(((t*m:ℕ):ℚ)*(w/(l:ℚ)^2)):=by
 have h':l*x*q<A*(t*m)*w:=by
  refine(Nat.mul_lt_mul_of_pos_right h hq).trans_le ?_
  rw[show A*(t*m*k)*q=A*(t*m)*(k*q) by ring]
  exact Nat.mul_le_mul_left _ hw
 have h'':(l:ℚ)*x*q<A*((t:ℚ)*m)*w:=by exact_mod_cast h'
 push_cast
 field_simp
 linarith only[h'']
theorem curve_bill(hl:0<l)(h:l*x<A*(t*m*q)):
  1*(x:ℚ)<(A:ℚ)*(((t*m:ℕ):ℚ)*(q/(l:ℚ))):=by
 have h':(l:ℚ)*x<(A:ℚ)*(t*m*q):=by exact_mod_cast h
 push_cast
 field_simp
 linarith only[h']
theorem swing_pay(hs:Speeds B l s v)(hm:0< m)(ha:a≤ m*s)(hb:b≤ m*v)
  (ht:p+e<k*t)(hc:k+540≤q)(hw:k*q≤w):
  Pay B m a b p e t ((q:ℚ)/l) ((w:ℚ)/l^2) ∧
  Pay B m a b p (e+(540*t-1)) t 1 ((q:ℚ)/l):=by
 have hc':p+(e+(540*t-1))<q*t:=by
  have h':=Nat.mul_le_mul_right t hc
  rw[Nat.add_mul] at h'
  omega
 have⟨hl,hr⟩:=scaled_bill hs hm ha hb ht
 have⟨hl',hr'⟩:=scaled_bill hs hm ha hb hc'
 exact⟨⟨surface_bill hs.pos (by omega) hw hl,surface_bill hs.pos (by omega) hw hr⟩,
  ⟨curve_bill hs.pos hl',curve_bill hs.pos hr'⟩⟩
variable{rate:MidRate}
theorem charge(h:rate.Valid d)(hk:rate.surface≤k):
  2*rate.x+(rate.x*rate.x-d*d)<k*(rate.x-18875):=by
 have h':=h.charges.1.trans_le (Nat.mul_le_mul_right _ hk)
 obtain⟨hd,hx,_⟩:=h.bounds
 have:d*d≤rate.x*rate.x:=Nat.mul_le_mul (by omega) (by omega)
 unfold MidRate.wt at h'
 omega
theorem standard_pay(hs:Speeds B l s v)(hm:0< m)(ha:a≤ m*s)(hb:b≤ m*v)
  (h:rate.Valid d)(hk:rate.surface≤75521):
  Pay B m a b (2*rate.x) (rate.x*rate.x-d*d) (rate.x-18875)
   (76061/(l:ℚ)) (5750000000/(l:ℚ)^2) ∧
  Pay B m a b (2*rate.x) (rate.x*rate.x-d*d+(540*(rate.x-18875)-1))
   (rate.x-18875) 1 (76061/(l:ℚ)):=by
 exact_mod_cast swing_pay (q:=76061) (w:=5750000000) hs hm ha hb (charge h hk) le_rfl (by decide)
end Aster71.Integral19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Integral19
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{R:Polynomial (Poly E)}{z:F}{p a b q r i j k:ℕ}
variable{M:Motion E J}{δ:Derivation ℤ F F}{d:Derivation ℤ E E}
  {P G C₀ A:Poly E}{Q F₀:ℕ→ Poly E}{n w c h N:ℕ}
theorem Costs.zero(a b:ℕ):Costs (0:Poly E) a b:=by
 constructor<;>intro i hi<;>simp at hi
theorem Costs.mono{a' b':ℕ}(h:Costs P a b)(ha:a≤a')(hb:b≤b'):
  Costs P a' b':=⟨h.1.mono ha,h.2.mono hb⟩
theorem Costs.neg(h:Costs P a b):Costs (-P) a b:=⟨h.1.neg,h.2.neg⟩
theorem Costs.of_total(h:P.totalDegree≤a)(hw:WeightCap Fin.val b P):
  Costs P a b:=⟨WeightCap.of_total h,hw⟩
/-- The W-degree and index are debited before any specialization to F.
The actual degree in F is allowed to be smaller. -/
def Bidegree(R:Polynomial (Poly E))(n w:ℕ):Prop:=
 ∀i,R.coeff i≠0→i≤n∧4*i≤w∧Costs (R.coeff i) (n-i) (w-4*i)
theorem Bidegree.at_top(h:Bidegree R n w)(hl:φ (R.coeff q)≠0):
  q≤n∧4*q≤w∧Costs (R.coeff q) (n-q) (w-4*q):=
 h q (fun h'=>hl (by rw[h',map_zero]))
theorem Bidegree.cost(h:Bidegree R n w)(hl:φ (R.coeff q)≠0)(i:ℕ)(hi:i≤q):
  Costs (R.coeff i) ((n-q)+(q-i)) ((w-4*q)+4*(q-i)):=by
 obtain⟨hn,hw,_⟩:=h.at_top hl
 by_cases he:R.coeff i=0
 · rw[he];exact Costs.zero _ _
 exact(h i he).2.2.mono (by omega) (by omega)
theorem Bidegree.gap[CharP E p](h:Bidegree R n w)(hr:0<r)(hrp:r≤p)
  (hR:R.map φ≠0)(hroot:(Polynomial.X-Polynomial.C z)^r∣R.map φ):
  let q:=(R.map φ).natDegree
  r≤q∧q≤n∧4*q≤w∧φ (R.coeff q)≠0∧Costs (R.coeff q) (n-q) (w-4*q) ∧
   ∃f:ℕ→ Poly E,
    φ (R.coeff q)*z^q= ∑i∈range (q-r+1),φ (f i)*z^i ∧
    ∀i≤q-r,Costs (f i) ((n-q)+(q-i)) ((w-4*q)+4*(q-i)):=by
 have hl:=actual_lead hR
 have⟨hn,hw,h₀⟩:=h.at_top hl
 have⟨hq,hf⟩:=gap_of_root hr hrp rfl hl hroot (h.cost hl)
 exact⟨hq,hn,hw,hl,h₀,hf⟩
/-- Linear differential equation at the function-field point, already
truncated to the largest nonzero coefficient. -/
structure Equation(φ:Poly E →+* F) (δ:Derivation ℤ F F)
  (G C₀:Poly E)(F₀:ℕ→ Poly E)(c j h:ℕ):Prop where
 lead:φ G≠0
 ode:φ G*δ^[h] (trajectory φ δ 4) =
  φ C₀ + ∑i∈range h,φ (F₀ i)*δ^[i] (trajectory φ δ 4)
 g:Costs G c j
 source:Costs C₀ (c+1) (j+4+h)
 lower:∀i<h,Costs (F₀ i) c (j+(h-i))
theorem Equation.pair[CharP E p](h₀:Equation φ δ G C₀ F₀ c j h)
  (hy:Coordinates φ δ)(hh:0<h)(hN:h≤N)
  (hdegree:Bidegree R n w)(hr:0<r)(hrp:r≤p)
  (hR:R.map φ≠0)
  (hroot:(Polynomial.X-Polynomial.C (trajectory φ δ 4))^r∣R.map φ):
  let q:=(R.map φ).natDegree
  ∃f:ℕ→ Poly E,
   PairLaw φ δ G C₀ (R.coeff q) F₀ f c j (n-q) (w-4*q) N h q r:=by
 obtain⟨hq,_,_,ha,hb,f,hf,hrest⟩:=hdegree.gap hr hrp hR hroot
 exact⟨f,hy,hh,hN,hr,hq,h₀.lead,ha,h₀.ode,hf,h₀.g,h₀.source,h₀.lower,hb,hrest⟩
end Aster71.Integral19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Integral19
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{I:Ideal (Poly E)}{ι:Type}{T:Finset ι}{j:ι→J→E}
  {M:Motion E J}{d:Derivation ℤ E E}{u:ℚ}
  {l s v S V n m k p b c:ℕ}{H Q U W:Poly E}
variable{D Z₀:Poly E}{R:Polynomial (Poly E)}{δ:Derivation ℤ F F}
  {w:ℕ}{x:F}
/-- Projective evaluation in the W variable. This clears one copy of D
per W degree, with no growth from differentiating the other coefficients. -/
def project(R:Polynomial (Poly E))(D Z₀:Poly E):Poly E:=
 ∑i∈range (R.natDegree+1),R.coeff i*Z₀^i*D^(R.natDegree-i)
theorem project_eq(φ:Poly E →+* F)(h:φ Z₀=φ D*x)(R:Polynomial (Poly E)):
  φ (project R D Z₀)=φ D^R.natDegree*R.eval₂ φ x:=by
 rw[project,map_sum,Polynomial.eval₂_eq_sum_range,mul_sum]
 apply sum_congr rfl
 intro i hi
 have hi':i≤R.natDegree:=Nat.lt_succ_iff.mp (mem_range.mp hi)
 rw[map_mul,map_mul,map_pow,map_pow,h,mul_pow]
 have he:=congrArg (fun n=>φ D^n) (Nat.add_sub_of_le hi')
 change φ D^(i+(R.natDegree-i))=φ D^R.natDegree at he
 rw[pow_add] at he
 rw[←he]
 ac_rfl
theorem project_weight{W:J→ℕ}{a:ℕ}
  (hd:WeightCap W S D)(hz:WeightCap W (S+a) Z₀)
  (h:∀i,R.coeff i≠0→a*i≤b∧WeightCap W (b-a*i) (R.coeff i)):
  WeightCap W (b+R.natDegree*S) (project R D Z₀):=by
 apply WeightCap.sum
 intro i hi
 by_cases ht:R.coeff i=0
 · rw[ht,zero_mul,zero_mul];exact WeightCap.zero
 have hi':i≤R.natDegree:=Nat.lt_succ_iff.mp (mem_range.mp hi)
 obtain⟨h₁,h₂⟩:=h i ht
 apply WeightCap.mono ((h₂.mul (hz.pow i)).mul (hd.pow _))
 have he:(R.natDegree-i)*S+i*S=R.natDegree*S:=by
  rw[←Nat.add_mul,Nat.sub_add_cancel hi']
 rw[Nat.mul_add,Nat.mul_comm i a]
 omega
theorem Bidegree.limit(h:Bidegree R n w):
  R.natDegree≤n∧R.natDegree≤w/4:=by
 by_cases he:R=0
 · simp[he]
 have hd:R.coeff R.natDegree≠0:=by
  rw[Polynomial.coeff_natDegree,Polynomial.leadingCoeff_ne_zero];exact he
 obtain⟨h₁,h₂,_⟩:=h _ hd
 exact⟨h₁,by omega⟩
theorem Bidegree.project_cost(h:Bidegree R n w)
  (hd:Costs D S V)(hz:Costs Z₀ (S+1) (V+4)):
  Costs (project R D Z₀) (n+R.natDegree*S) (w+R.natDegree*V):=by
 constructor
 · apply project_weight hd.1 hz.1
   intro i hi
   obtain⟨hn,_,hm⟩:=h i hi
   simpa only[Nat.one_mul] using And.intro hn hm.1
 apply project_weight hd.2 hz.2
 intro i hi
 obtain⟨_,hw,hm⟩:=h i hi
 exact⟨hw,hm.2⟩
theorem Bidegree.transfer(h:Bidegree R n w)
  (heavy:Heavy B I T j s v l u m)(hs:Speeds B l s v)
  (hd:Costs D S V)(hz:Costs Z₀ (S+1) (V+4))
  (ha:n+R.natDegree*S≤ m*s)(hb:w+R.natDegree*V≤ m*v)
  (hk:RingHom.ker φ=I)(hu:φ D≠0)(hx:φ Z₀=φ D*x)
  (y:ι→E)(hpoint:∀z∈T,eval (j z) Z₀=eval (j z) D*y z)
  (he:∀z∈T,R.eval₂ (eval (j z)) (y z)=0):
  R.eval₂ φ x=0:=by
 have hc:=h.project_cost hd hz
 have tariff:Tariff B s v (project R D Z₀) m:=
  ⟨by rw[hs.first];exact hc.1.mono ha,by rw[hs.second];exact hc.2.mono hb⟩
 have hm:project R D Z₀∈I:=by
  apply heavy.contains tariff (t:=1) (by decide) (by simp)
  intro z ht
  rw[thick_one,aeval_eq_eval,project_eq _ (hpoint z ht),he z ht,mul_zero]
 rw[←hk,RingHom.mem_ker,project_eq _ hx] at hm
 exact(mul_eq_zero.mp hm).resolve_left (pow_ne_zero _ hu)
theorem Bidegree.fourth(h:Bidegree R n w)
  (heavy:Heavy B I T j s v l u m)(hs:Speeds B l s v)
  (h₁:M.Small B.S S)(h₂:M.Small B.T V)
  (ha:n+R.natDegree*S≤ m*s)(hb:w+R.natDegree*V≤ m*v)
  (hreg:∀z∈T,M.Regular d (j z))
  (path:Journey φ d δ M)(hy:Coordinates φ δ)(hk:RingHom.ker φ=I)
  (he:∀z∈T,R.eval₂ (eval (j z)) (d (j z 3))=0):
  (R.map φ).eval (trajectory φ δ 4)=0:=by
 rw[hs.first] at h₁
 rw[hs.second] at h₂
 have hD:M.D∉I:=
  expensive_avoids heavy.dim_eq (mul_nonneg heavy.pos (by positivity)) heavy.excess
   (fun z hz=>(hreg z hz).unit)
 rw[←hk,RingHom.mem_ker] at hD
 have hz:Costs (M.v 3) (S+1) (V+4):=
  ⟨(h₁.velocity 3).mono (Nat.add_comm _ _).le,
   (h₂.velocity 3).mono (by change 3+V≤V+4;omega)⟩
 have hx:φ (M.v 3)=φ M.D*trajectory φ δ 4:=by
  rw[←trajectory.step _ _ 3,show trajectory φ δ 3=_ from hy 3,←path.tangent,
   Motion.differential,dr_X]
 rw[Polynomial.eval_map]
 exact h.transfer heavy hs ⟨h₁.denom,h₂.denom⟩ hz ha hb hk hD hx (fun z=>d (j z 3))
  (fun z ht=>(hreg z ht).velocity 3) he
/-- The ordinary middle profile. This uses the actual order of R
before specialization, bounded by w/4, and the original motion. -/
theorem Bidegree.profile(h:Bidegree R n w)
  (heavy:Heavy B I T j s v l u m)(hs:Speeds B l s v)
  (h₁:M.Small B.S S)(h₂:M.Small B.T V)
  (hS:S≤604)(hV:V≤259)
  (hs':188≤ s)(hv':62≤v)
  (hbudget:(437≤ m∧n≤791∧w≤412)∨(20000≤ m∧n≤18000∧w≤18000))
  (hreg:∀z∈T,M.Regular d (j z))
  (path:Journey φ d δ M)(hy:Coordinates φ δ)(hk:RingHom.ker φ=I)
  (he:∀z∈T,R.eval₂ (eval (j z)) (d (j z 3))=0):
  (R.map φ).eval (trajectory φ δ 4)=0:=by
 have hq:=h.limit.2
 have ha:n+R.natDegree*S≤ m*s:=by
  rcases hbudget with ⟨hm,hn,hw⟩|⟨hm,hn,hw⟩
  · exact(Nat.add_le_add hn (Nat.mul_le_mul (by omega:R.natDegree≤103) hS)).trans
     ((by decide:791+103*604≤437*188).trans (Nat.mul_le_mul hm hs'))
  exact(Nat.add_le_add hn (Nat.mul_le_mul (by omega:R.natDegree≤4500) hS)).trans
   ((by decide:18000+4500*604≤20000*188).trans (Nat.mul_le_mul hm hs'))
 have hb:w+R.natDegree*V≤ m*v:=by
  rcases hbudget with ⟨hm,hn,hw⟩|⟨hm,hn,hw⟩
  · exact(Nat.add_le_add hw (Nat.mul_le_mul (by omega:R.natDegree≤103) hV)).trans
     ((by decide:412+103*259≤437*62).trans (Nat.mul_le_mul hm hv'))
  exact(Nat.add_le_add hw (Nat.mul_le_mul (by omega:R.natDegree≤4500) hV)).trans
   ((by decide:18000+4500*259≤20000*62).trans (Nat.mul_le_mul hm hv'))
 exact h.fourth heavy hs h₁ h₂ ha hb hreg path hy hk he
end Aster71.Integral19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Integral19
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{I:Ideal (Poly E)}{ι:Type}{T:Finset ι}{j:ι→J→E}
  {M:Motion E J}{d:Derivation ℤ E E}{u:ℚ}
  {l s v S V n m k p b c:ℕ}{H Q U W:Poly E}
variable{D Z₀:Poly E}{R:Polynomial (Poly E)}{δ:Derivation ℤ F F}
  {w:ℕ}{x:F}
variable{r:ℕ}
theorem Bidegree.partial_cost(h:Bidegree R n w)(k:ℕ):
  Bidegree (Polynomial.derivative^[k] R) (n-k) (w-4*k):=by
 intro i hi
 rw[Polynomial.coeff_iterate_derivative] at hi ⊢
 have h₀:R.coeff (i+k)≠0:=fun he=>hi (by rw[he,smul_zero])
 obtain⟨ha,hb,hc⟩:=h (i+k) h₀
 have scalar:=fun (a:E)=>And.intro (hc.1.scal a) (hc.2.scal a)
 refine⟨by omega,by omega,?_⟩
 have hh:=scalar ((i+k).descFactorial k)
 rw[map_natCast] at hh
 rw[nsmul_eq_mul]
 exact⟨hh.1.mono (by omega),hh.2.mono (by omega)⟩
theorem derivative_degree(R:Polynomial (Poly E))(k:ℕ):
  (Polynomial.derivative^[k] R).natDegree≤R.natDegree:=by
 induction k with
 | zero=>exact le_rfl
 | succ k ih=>
  rw[Function.iterate_succ_apply']
  exact(Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans ih)
theorem root_power[CharP F p]{P:Polynomial F}(hr:r≤p)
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
end Aster71.Integral19
end
end
