import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option linter.all false
set_option Elab.async false
section ProofsTMiddle69
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
section
open B6430Wall1R B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

structure Middle69 (i v k r e w g a:ℤ) : Prop where
  shift : a+2*g-2*w≤k ∨ r-2*w≤2*k
  three : g=0 → v=1 → k=1-2*w ∨ 2+r-2*w≤2*k
  small : g=0 → r=1 → w=1 → False
  large : w≤r+i ∨ 2*w+e≤r+2*g+2*i ∨ 10*w+4*e≤8*r+8*g+10*i+4

private theorem middle_charge69 {i r w g e q t m f c j b:ℤ}
    (h1:t=2*j+e) (h2:q=t+2*f) (h3:r=t+2*c) (h4:-i≤b)
    (h5:2*w-r≤max 0 (2*m-q)+2*i)
    (h6:f-i-(g-w)-(max 0 (q-(m+1)/2-b-i)+1)/2≤j+2*c)
    (full:r≤q) (spill:r+2*i<2*w) :
    2*w+e≤r+2*g+2*i ∨ 10*w+4*e≤8*r+8*g+10*i+4:=by
  have h:2*w-r≤2*m-q+2*i:=by omega
  clear h5
  by_cases hm:q≤(m+1)/2+b+i
  ·left;omega
  right;omega

private theorem middle_local69 {b:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
    (p:TerminalPointRows kind n)
    (st:AstraLog6430.Site kind.lowAllowance b kind.threeCredit n.determinantRoot
       (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection))
    (far:2*n.terminalDenominator+n.finalSource+kind.lowAllowance<n.secondNumerator-n.firstDirection →
       n.secondNumerator-n.firstDirection=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource)) :
    Middle69 kind.lowAllowance kind.threeCredit n.determinantRoot (2*n.terminalDenominator+n.finalSource)
      n.finalSource (n.secondNumerator-n.firstDirection) n.secondNumerator n.leading:=by
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  have sr:r=n.firstCoefficient+2*n.crossPolynomial:=by
    have h:=p.second_factor
    have z:=p.D_eq
    unfold r
    omega
  have pair:2*n.shiftedRoot=r+n.wronskianOrder-2*w:=by
    have u:=p.w_eq
    have v:=p.phi_eq
    have q:=p.wronskian
    unfold w;omega
  have pm:n.polarOrder=n.leading+2*n.secondNumerator-2*w:=by
    have a:=p.polar_eq
    unfold w;omega
  have nq:0≤n.wronskianOrder:=by
    have u:=p.effective_pole_nonneg
    have v:=p.effective_pole_cap
    omega
  have shift:2*w-r≤max 0 (2*n.effectivePole-n.wronskianOrder)+2*kind.lowAllowance:=by
    have h:=p.shift_cap
    have l:=p.loss
    have v:=p.phi_eq
    unfold w
    omega
  have cost:=p.middle_plane
  unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at cost
  rw [p.cross_formula] at cost
  have fee : n.firstNumerator-kind.lowAllowance-(n.secondNumerator-w)-
      (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-kind.lowAllowance)+1)/2≤n.secondCoefficient+2*n.crossPolynomial:=by
    have eq:n.secondNumerator-w=n.firstDirection:=by unfold w;omega
    rwa [eq]
  have apply_cost:=middle_charge69 p.second_factor p.wronskian sr p.middle_lower shift fee
  have tri:=p.root_triangle
  change Middle69 _ _ _ r _ w _ _
  constructor
  ·omega
  ·intro g v
   have kt:kind=.three:=by clear * - v;cases kind <;> simp_all [TerminalSiteKind.threeCredit]
   have tp:=p.polar_triangle
   have a:=p.three_leading kt
   have cap:=p.three_effective_pole_cap kt
   have m:=p.effective_pole_nonneg
   omega
  ·intro g er ew
   have en:n.finalSource=1:=by
    have v:=p.second_source_simple
    unfold r at er
    omega
   have ho:kind.isNode=0:=by
    by_contra hn
    have ok:kind.isNode=1:=by clear * - hn;cases kind <;> simp_all [TerminalSiteKind.isNode]
    have he:=p.originY1 ok
    rw[if_neg (by omega)] at he
    omega
   have iz:kind.lowAllowance=0:=by
    clear * - ho;cases kind <;> simp_all [TerminalSiteKind.isNode,TerminalSiteKind.lowAllowance]
   have qr:r≤n.wronskianOrder:=by
    have u:=p.source_lower
    have a:=p.first_numerator_nonneg
    have b:=p.second_factor
    have q:=p.wronskian
    omega
   have c:=apply_cost qr (by omega)
   omega
  ·by_cases z:w≤r+kind.lowAllowance
   ·exact Or.inl z
   right
   have u:=far (by exact lt_of_not_ge z)
   change w=2*n.secondNumerator+n.leading-r at u
   have ki:=st.k
   have ii:=st.ii
   have rn:=st.rn
   change 0≤r at rn
   have h:=p.shift_triangle
   exact apply_cost (by omega) (by omega)

theorem middle_at69 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
    {j l:ℕ} {z u a d:ℤ}
    (fr:Frame j l (squarePolarAllowance D x) (orderOneCredit D x) (alphaThreeCredit D x)
      (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
      (ord x (ext (A.terminalY B))) (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
      (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2)))) z u a d) :
    Middle69 (squarePolarAllowance D x) (alphaThreeCredit D x) (ord x (ext A.terminalK))
      (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))) (ord x (ext (A.terminalY B)))
      (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
      (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2)))):=by
  obtain ⟨kind,h⟩:=exists_terminalSiteAt D input.cap x
  obtain ⟨m,p⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.width input.cap input.primitive x h
  obtain ⟨_,ai,av⟩:=h.site_values
  rw[ai,av] at fr ⊢
  apply middle_local69 p fr.st
  have kn:=fr.st.k
  have cs:=fr.cases
  dsimp only at cs
  change 2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))+kind.lowAllowance <
    ord x (ext (planeMap (A.secondG B)))-ord x (ext R) → _
  intro z0
  change ord x (ext (planeMap (A.secondG B)))-ord x (ext R) =
    2*ord x (ext (planeMap (A.secondG B)))+ord x (ext (planeMap (D.gj 2)))-
     (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
  rcases cs with ⟨_,u,_⟩|⟨_,_,_,⟨_,_,_,u,_⟩|⟨u,_⟩|⟨u,_⟩⟩
  ·omega
  ·exact u.resolve_left (not_le.mpr z0)
  ·omega
  ·exact u

end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTMiddle69

section ProofsTZ5Locator67
set_option linter.all false
set_option Elab.async false
section EarlierProof
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60.Z5
open Polynomial B6407NativePlace
open scoped BigOperators Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "∂" => rationalDerivative

/-- Retain only the low terms of the locator when bounding the degree
of a derivative. The other summand can be absorbed into a square. -/
structure Split (Y₀ : E) : Prop where
 nz : Y₀ ≠ 0
 dy : ∂ Y₀ ≠ 0
 simple : ∀ l : ℕ, l < 4 → ∃ V : E, ∂ V = 0 ∧ ∂ Y₀ = V^(2^l)
 split : ∀ l : ℕ, l < 4 → ∃ P V : E, P ≠ 0 ∧ (∀ x, 0 ≤ ord x P) ∧
   spatialDegree P < 2*(2:ℤ)^l ∧ Y₀/∂ Y₀ = P + (V^2)^(2^l)

lemma nz {A:E} (d : ∂ A ≠ 0) : A ≠ 0 := by
 intro h
 apply d
 rw[h, general_derivative_zero]

lemma square_zero (A:E) : ∂ (A^2) = 0 := by
 rw[pow_two, rationalDerivative_mul, mul_comm A, CharTwo.add_self_eq_zero]

lemma add_zero (A:E) : A + A = 0 := CharTwo.add_self_eq_zero _

lemma unit_order {A:E} (an:A≠0) (x:F) : ord x A ≤ 0 ∨ 1 ≤ ord x A := by omega

lemma cancel_pow (a b:E) (d:ℕ) :
 (a+b)^(2^d) = a^(2^d)+b^(2^d) :=
 add_pow_char_pow _ _ 2 d

lemma ds_shift {A V:E} (dv:∂ V=0) : ∂ (A+V)=∂ A := by
 rw[rationalDerivative_add,dv, _root_.add_zero]

lemma round16 {l:ℕ} (small:l<4) {p n a b:ℤ} (power:p=(2:ℤ)^l)
 (low:n-n%2 ≤ p*a) (hi:a-a%2 ≤ b) : max (n-n%16) (n+2-(n+2)%16-4) ≤ p*b := by
 rw[max_le_iff]
 subst p
 interval_cases l <;> norm_num at * <;> omega

lemma neg2 {u v:ℤ} (lo:u-u%2≤v) (h:u<0) : 2*u≤v := by omega

lemma ratio_order {A:E} (an:A≠0) (da:∂ A≠0) (x:F) :
 ord x (A/∂ A)≤ord x A%2 := by
 rw[ord_div x an da]
 have:=rational_derivative_lower_order x an da
 omega

lemma ratio_degree {A:E} (an:A≠0) (da:∂ A≠0) :
 1 ≤ spatialDegree (A/∂ A) := by
 rw[spatialDegree_div an da]
 have:=rational_derivative_spatial_degree_le A da
 omega

variable {Y₀ M U:FractionRing (Polynomial F)} {l:Nat}

lemma shifted (s:Split Y₀) (A:E) (sm:l<4)
 (eq:A+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0) :
 ∃ P W:E, P≠0 ∧ (∀x,0≤ord x P) ∧ spatialDegree P<2*(2:ℤ)^l ∧
  W≠0 ∧ ∂ W=∂ U ∧ A+P=W^(2^l) := by
 obtain ⟨P,V,pn,reg,hd,de⟩:=s.split l sm
 have ds:∂ (U+V^2)=∂ U:=by rw[rationalDerivative_add,square_zero,_root_.add_zero]
 refine ⟨P,U+V^2,pn,reg,hd,nz (by rw[ds];exact du),ds,?_⟩
 rw[cancel_pow,←eq,de,←add_assoc,add_assoc (A+P),add_zero,_root_.add_zero]

lemma ratio_at_infty (s:Split Y₀) (mn:M≠0) (dm:∂ M≠0) (sm:l<4)
 (eq:M/∂ M+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0) :
 spatialDegree ((∂ U)^(2^l)/(M/∂ M)^2) ≤ 0 := by
 obtain ⟨P,W,pn,_,hd,wn,dw,e⟩:=shifted s _ sm eq du
 have an:=div_ne_zero mn dm
 have sn:M/∂ M+P≠0:=by rw[e];exact pow_ne_zero _ wn
 have deg:=spatialDegree_add_le sn
 rw[e,spatialDegree_pow wn,Nat.cast_pow,Nat.cast_ofNat] at deg
 have dw':∂ W≠0:=by rw[dw];exact du
 have b:=rational_derivative_spatial_degree_le W dw'
 rw[dw] at b
 have lo:=ratio_degree mn dm
 rw[spatialDegree_div (pow_ne_zero _ du) (pow_ne_zero _ an),spatialDegree_pow du,
   spatialDegree_pow an,Nat.cast_pow,Nat.cast_ofNat]
 clear * - sm hd deg b lo
 interval_cases l <;> norm_num at * <;> omega

lemma ratio_at_point (s:Split Y₀) (mn:M≠0) (dm:∂ M≠0) (sm:l<4)
 (eq:M/∂ M+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0) (x:F) :
 -2*(ord x M%2) ≤ ord x ((∂ U)^(2^l)/(M/∂ M)^2) := by
 obtain ⟨P,W,pn,reg,_,wn,dw,e⟩:=shifted s _ sm eq du
 have an:=div_ne_zero mn dm
 have sn:M/∂ M+P≠0:=by rw[e];exact pow_ne_zero _ wn
 have tr:=min_le_ord_add x an pn sn
 rw[e,ord_pow x wn,Nat.cast_pow,Nat.cast_ofNat] at tr
 have dw':∂ W≠0:=by rw[dw];exact du
 have b:=rational_derivative_lower_order x wn dw'
 rw[dw] at b
 have lo:=ratio_order mn dm x
 have r:=reg x
 rw[ord_div x (pow_ne_zero _ du) (pow_ne_zero _ an),ord_pow x du,
   ord_pow x an,Nat.cast_pow,Nat.cast_ofNat]
 clear * - sm tr b lo r
 interval_cases l <;> norm_num at * <;> omega

variable {f:FractionRing (Polynomial F)}

lemma derivative_one : ∂ (1:E) = 0 := by
 rw[←one_pow (2:ℕ),square_zero]

lemma near_order (df:∂ f≠0) (x:F) :
 ord x (f+1)-ord x (f+1)%2 ≤ ord x (∂ f) := by
 have dz:∂ (f+1)=∂ f:=ds_shift derivative_one
 have dn:∂ (f+1)≠0:=by rw[dz];exact df
 have b:=rational_derivative_lower_order x (nz dn) dn
 rwa[dz] at b

lemma near_unit (s:Split Y₀) (df:∂ f≠0) (x:F)
 (ey:0≤ord x Y₀) (uy:ord x (∂ Y₀)=0) (fu:ord x f=0)
 (nh:12≤ord x (f+1)) :
 ord x (∂ (Y₀*f))=0 := by
 have lo:=near_order df x
 have h:=ord_add_of_lt x (mul_ne_zero s.dy (nz df)) (mul_ne_zero s.nz df) (by
   rw[ord_mul x s.dy (nz df),ord_mul x s.nz df]
   omega)
 rw[rationalDerivative_mul,h.2,ord_mul x s.dy (nz df),uy,fu,_root_.add_zero]

/-- With a unit derivative of the product, the shifted quotient measures
the logarithmic derivative exactly, including both locator factors. -/
lemma ratio_exact (s:Split Y₀) (df:∂ f≠0) (dm:∂ (Y₀*f)≠0) (x:F)
 (uy:ord x (∂ Y₀)=0) (fu:ord x f=0) (pos:0<ord x Y₀+ord x (∂ f/f)) :
 ord x (∂ (Y₀*f))=0 ∧
 ord x (Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀)=ord x (∂ f/f)+2*ord x Y₀ := by
 rw[ord_div x df (nz df),fu,sub_zero] at pos ⊢
 have h:=ord_add_of_lt x (mul_ne_zero s.dy (nz df)) (mul_ne_zero s.nz df) (by
   rw[ord_mul x s.dy (nz df),ord_mul x s.nz df,uy,fu]
   omega)
 have unit:ord x (∂ (Y₀*f))=0:=by
  rw[rationalDerivative_mul,h.2,ord_mul x s.dy (nz df),uy,fu,_root_.add_zero]
 refine ⟨unit,?_⟩
 have eq:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=Y₀^2*∂ f/(∂ (Y₀*f)*∂ Y₀):=by
  rw[div_add_div _ _ dm s.dy]
  congr 1
  rw[rationalDerivative_mul]
  linear_combination (Y₀*f*∂ Y₀)*CharTwo.two_eq_zero (R:=E)
 rw[eq,ord_div x (mul_ne_zero (pow_ne_zero 2 s.nz) df) (mul_ne_zero dm s.dy),
   ord_mul x (pow_ne_zero 2 s.nz) df,ord_pow x s.nz,ord_mul x dm s.dy,unit,uy]
 norm_num
 omega

lemma near_odd69 (df:∂ f≠0) (x:F) (fu:ord x f=0) (on1:ord x (f+1)%2=1) :
 ord x (∂ f/f)=ord x (f+1)-1:=by
 have dz:∂ (f+1)=∂ f:=ds_shift derivative_one
 have dn:∂ (f+1)≠0:=by rw[dz];exact df
 rw[ord_div x df (nz df),fu,sub_zero,←dz]
 exact (rational_derivative_odd_order x (nz dn) on1).2

lemma near_D (df:∂ f≠0) (x:F) (fu:ord x f=0) :
 ord x (f+1)-ord x (f+1)%2≤ord x (∂ f/f):=by
 rw[ord_div x df (nz df),fu,sub_zero]
 exact near_order df x

/-- An odd multiple of the power is separated from any multiple of 32
by at least that power. -/
lemma ratio_round68 {g e D c b p:ℤ} (sm:l<4) (hp:p=(2:ℤ)^l) (gd:32∣g)
 (ord:p*c=D+2*e) (der:c-c%2≤b) :
 D-8≤p*b-2*e ∧ (g-2*e≤p*b-2*e ∨ 2*D-g+2*e≤p*b-2*e) := by
 subst p
 interval_cases l <;> norm_num at * <;> omega

def RatioNear68 (e D y:ℤ) : Prop :=
 ∀g:ℤ, 32∣g → D-8≤y ∧ (g-2*e≤y ∨ 2*D-g+2*e≤y)

lemma ratio_near (s:Split Y₀) (df:∂ f≠0) (dm:∂ (Y₀*f)≠0) (sm:l<4)
 (eq:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0) (x:F)
 (ey:0≤ord x Y₀) (uy:ord x (∂ Y₀)=0) (fu:ord x f=0)
 (nh:0<ord x (f+1)) :
 RatioNear68 (ord x Y₀) (ord x (∂ f/f)) (ord x ((∂ U)^(2^l)/(Y₀*f/∂ (Y₀*f))^2)) := by
 have mn:=mul_ne_zero s.nz (nz df)
 intro g gd
 by_cases pos:0<ord x Y₀+ord x (∂ f/f)
 ·obtain ⟨unit,ord⟩:=ratio_exact s df dm x uy fu pos
  rw[eq,ord_pow x (nz du),Nat.cast_pow,Nat.cast_ofNat] at ord
  rw[ord_div x (pow_ne_zero _ du) (pow_ne_zero _ (div_ne_zero mn dm)),
     ord_pow x du,ord_pow x (div_ne_zero mn dm),ord_div x mn dm,unit,
     ord_mul x s.nz (nz df),fu,_root_.add_zero,sub_zero,Nat.cast_pow,Nat.cast_ofNat]
  exact ratio_round68 sm rfl gd ord (rational_derivative_lower_order x (nz du) du)
 have lo:=near_D df x fu
 have bound:=ratio_at_point s mn dm sm eq du x
 rw[ord_mul x s.nz (nz df),fu,_root_.add_zero] at bound
 omega

lemma log_mod68 (s:Split Y₀) (df:∂ f≠0) (dm:∂ (Y₀*f)≠0)
 (R:E) (eq:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=R^(16:ℕ)) (x:F)
 (ey:0≤ord x Y₀) (uy:ord x (∂ Y₀)=0) (fu:ord x f=0)
 (nh:0<ord x (f+1)) :
 (ord x (∂ f/f)+2*ord x Y₀)%16=0 := by
 by_cases pos:0<ord x Y₀+ord x (∂ f/f)
 ·have h:=(ratio_exact s df dm x uy fu pos).2
  have rn:R≠0:=by
   intro rz
   have z:ord x (0:E)=0:=by simp[ord]
   rw[eq,rz,zero_pow (by decide : (16:ℕ)≠0), z] at h
   omega
  rw[eq,ord_pow x rn] at h
  norm_num at h
  omega
 have lo:=near_D df x fu
 omega

lemma shifted_log (s:Split Y₀) (df:∂ f≠0) (sm:l<4)
 (eq:∂ (Y₀*f)=U^(2^l)) (du:∂ U≠0) (x:F)
 (ey:0≤ord x Y₀) (nh:12≤ord x (f+1)) :
 max (ord x Y₀+ord x (f+1)-(ord x Y₀+ord x (f+1))%16) (ord x Y₀+ord x (f+1)+2-(ord x Y₀+ord x (f+1)+2)%16-4) ≤ (2:ℤ)^l*ord x (∂ U) := by
 obtain ⟨V,dv,hv⟩:=s.simple l sm
 have de:∂ (Y₀*(f+1))=(U+V)^(2^l):=by
  rw[cancel_pow,←hv,←eq,mul_add,mul_one,rationalDerivative_add]
 have dz:∂ (U+V)=∂ U:=ds_shift dv
 have dn:∂ (U+V)≠0:=by rw[dz];exact du
 have fn:∂ (f+1)≠0:=by rw[rationalDerivative_add,derivative_one,_root_.add_zero];exact df
 have nn:=nz dn
 have d0:∂ (Y₀*(f+1))≠0:=by rw[de];exact pow_ne_zero _ nn
 have h:=rational_derivative_lower_order x (mul_ne_zero s.nz (nz fn)) d0
 rw[de,ord_pow x nn,Nat.cast_pow,Nat.cast_ofNat,ord_mul x s.nz (nz fn)] at h
 have q:=rational_derivative_lower_order x nn dn
 rw[dz] at q
 exact round16 sm rfl (by omega:ord x Y₀+ord x (f+1)-(ord x Y₀+ord x (f+1))%2 ≤ (2:ℤ)^l*ord x (U+V)) q

lemma sixteenth_finite (s:Split Y₀) (A R:E) (eq:A+Y₀/∂ Y₀=R^(16:ℕ))
 (an:A≠0) (x:F) (neg:ord x A<0) : 16 ∣ ord x A := by
 obtain ⟨P,V,pn,reg,_,de⟩:=s.split 3 (by decide)
 have h:A+P=(R+V)^(2^4):=by
  rw[cancel_pow,show 2^4=(16:ℕ) by decide,←eq,de,←add_assoc,
   add_assoc (A+P),←pow_mul,show 2*2^3=(16:ℕ) by decide,add_zero,_root_.add_zero]
 have z:=ord_add_of_lt x an pn (neg.trans_le (reg x))
 have n:R+V≠0:=by
  intro hn; apply z.1
  rw[h,hn,zero_pow (by decide : 2^4≠(0:ℕ))]
 rw[←z.2,h,ord_pow x n]
 norm_num

def tariff (m:ℤ):ℤ := if 8≤m%16 then -8 else if 4≤m%16 then -4 else 0

lemma floor_log {a b t p:ℤ} (pos:0<l) (sm:l<4) (hp:p=(2:ℤ)^l) (h:t%4≤1)
 (lo:a-a%2≤b) (bd:t-p*a≤t%2) (dv:t-p*a<0 → 16 ∣ t-p*a) :
 tariff t≤p*(b-a) := by
 have alt:t-p*a=0 ∨ t-p*a=1 ∨ 16 ∣ t-p*a:=by
  by_cases n:t-p*a<0
  ·exact .inr (.inr (dv n))
  omega
 clear dv
 unfold tariff
 subst p
 interval_cases l <;> norm_num at * <;> split_ifs <;> omega

lemma log_at_point (s:Split Y₀) (mn:M≠0) (dm:∂ M≠0)
 (R:E) (eq:M/∂ M+Y₀/∂ Y₀=R^(16:ℕ)) (sm:l<4) (de:∂ M=U^(2^l)) (du:∂ U≠0)
 (x:F) (tw:ord x M%4≤1) :
 tariff (ord x M) ≤ ord x ((∂ U/U)^(2^l)) := by
 have un:=nz du
 have b:=ratio_order mn dm x
 have d:=sixteenth_finite s _ R eq (div_ne_zero mn dm) x
 rw[ord_div x mn dm,de,ord_pow x un,Nat.cast_pow,Nat.cast_ofNat] at b d
 rw[ord_pow x (div_ne_zero du un),ord_div x du un,Nat.cast_pow,Nat.cast_ofNat]
 have pos:0<l:=by
  by_contra! h
  have zl:l=0:=by omega
  rw[zl,pow_zero,pow_one] at de
  apply du
  rw[←de]
  exact square_zero (rationalOdd M)
 exact floor_log pos sm rfl tw (rational_derivative_lower_order x un du) b d

lemma log_near (s:Split Y₀) (df:∂ f≠0) (dm:∂ (Y₀*f)≠0) (sm:l<4)
 (de:∂ (Y₀*f)=U^(2^l)) (du:∂ U≠0) (x:F)
 (ey:0≤ord x Y₀) (eu:ord x Y₀≤1) (uy:ord x (∂ Y₀)=0)
 (fu:ord x f=0) (nh:0<ord x (f+1))
 (lo:tariff (ord x (Y₀*f))≤ord x ((∂ U/U)^(2^l))) :
 max (ord x Y₀+ord x (f+1)-(ord x Y₀+ord x (f+1))%16) (ord x Y₀+ord x (f+1)+2-(ord x Y₀+ord x (f+1)+2)%16-4)≤ord x ((∂ U/U)^(2^l)) := by
 by_cases h:ord x Y₀+ord x (f+1)<14
 ·rw[ord_mul x s.nz (nz df),fu,_root_.add_zero] at lo
  unfold tariff at lo
  rw[max_le_iff]
  split_ifs at lo <;> omega
 have q:=shifted_log s df sm de du x ey (by omega)
 have z:=near_unit s df x ey uy fu (by omega)
 rw[de,ord_pow x (nz du),Nat.cast_pow,Nat.cast_ofNat] at z
 rw[ord_pow x (div_ne_zero du (nz du)),ord_div x du (nz du),Nat.cast_pow,Nat.cast_ofNat,mul_sub,z,sub_zero]
 exact q

lemma no41 (mn:M≠0) (R:E) (de:∂ M=R^(2^4)) (x:F) : ord x M≠41 := by
 intro e
 have h:=rational_derivative_odd_order x mn (by omega)
 have rn:R≠0:=by
  intro z; apply h.1; rw[de,z,zero_pow (by decide : 2^4≠(0:ℕ))]
 rw[de,ord_pow x rn] at h
 norm_num at h
 omega

def Near (Y₀ f:E) (x:F) : Prop :=
  0≤ord x Y₀ ∧ ord x Y₀≤1 ∧ ord x (∂ Y₀)=0 ∧ ord x f=0 ∧ 0<ord x (f+1)

def First (Y₀ f T:E) : Prop :=
  (∀x:F,-2*(ord x (Y₀*f)%2)≤ord x T) ∧
  ∀x:F, Near Y₀ f x → RatioNear68 (ord x Y₀) (ord x (∂ f/f)) (ord x T)

def Second (Y₀ f T:E) : Prop :=
  (∀x:F,tariff (ord x (Y₀*f))≤ord x T) ∧
  ∀x:F, Near Y₀ f x → (ord x (∂ f/f)+2*ord x Y₀)%16=0 ∧
   max (ord x (f+1)+ord x Y₀-(ord x (f+1)+ord x Y₀)%16) (ord x (f+1)+ord x Y₀+2-(ord x (f+1)+ord x Y₀+2)%16-4)≤ord x T

/-- Three alternatives for the fifth power-of-two level. Removing the
simple locator contribution from the reciprocal logarithmic derivative
lets us distinguish the two charges without a degree loss at infinity. -/
theorem three (s:Split Y₀) (df:∂ f≠0) (tw:∀x:F,ord x (Y₀*f)%4≤1) :
 (∃R:E,∂ (Y₀*f)=R^(2^4)) ∨
 ∃ T:E, spatialDegree T≤0 ∧ (First Y₀ f T ∨ Second Y₀ f T) := by
 have mn:=mul_ne_zero s.nz (nz df)
 rcases terminal_power_or_derivative (∂ (Y₀*f)) 4 with ⟨R,dr⟩|⟨l,sm,W,dw,de⟩
 ·exact Or.inl ⟨R,dr⟩
 have dm:∂ (Y₀*f)≠0:=by rw[de];exact pow_ne_zero _ (nz dw)
 right
 rcases terminal_power_or_derivative (Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀) 4 with ⟨R,dr⟩|⟨h,hs,U,du,eq⟩
 ·have bound:=terminal_log_degree (nz dw) dw
  have wn:=div_ne_zero dw (nz dw)
  have pay:=fun x=>log_at_point s mn dm R dr sm de dw x (tw x)
  refine ⟨_,?_,Or.inr ⟨pay,?_⟩⟩
  ·rw[spatialDegree_pow wn]
   exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
  rintro x ⟨ey,eu,uy,fu,nh⟩
  refine ⟨log_mod68 s df dm R dr x ey uy fu nh,?_⟩
  rw[add_comm (ord x (f+1))]
  exact log_near s df dm sm de dw x ey eu uy fu nh (pay x)
 refine ⟨_,ratio_at_infty s mn dm hs eq du,Or.inl ⟨ratio_at_point s mn dm hs eq du,?_⟩⟩
 rintro x ⟨ey,_,uy,fu,nh⟩
 exact ratio_near s df dm hs eq du x ey uy fu nh
end ProximityPrize.SubmissionBinaryLower.T60.Z5
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
section
open B6430Wall1R B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 720000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
local notation "jK" => algebraMap K L
private lemma planeN5 {a:K[X]} (ha:a≠0) : planeMap a≠0 :=
 (_root_.map_ne_zero_iff planeMap (IsFractionRing.injective K[X] E)).mpr ha
theorem extN5 {a:K[X]} (ha:a≠0) : ext (planeMap a)≠0 :=
 (_root_.map_ne_zero_iff ext (ext).injective).mpr (planeN5 ha)

theorem z5dy67 : rationalDerivative (ext (A.terminalY B))=(ext (planeMap B.den))^4:=by
 have der₂ (p:K[X]):(p^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative p) p]
  exact CharTwo.add_self_eq_zero _
 have der₄ (p:K[X]):(p^4).derivative=0:=by rw[show (4:ℕ)=2*2 by decide,pow_mul,der₂]
 have dy₀:(alphaY (C A.eta) B.num B.den).derivative=B.den^4:=by
  simp only[alphaY,derivative_add,derivative_mul,der₄,derivative_X,der₂,mul_zero,zero_mul,add_zero,zero_add,mul_one]
 change rationalDerivative (ext (algebraMap K[X] E (alphaY (C A.eta) B.num B.den)))=_
 rw[rationalDerivative_extend,rationalDerivative_algebraMap,dy₀,map_pow,map_pow]

private lemma ratio5 {F:Type*} [Field F] [CharP F 2] {u v a b c:F}
 (an:a≠0) (bn:b≠0) (h:u*b^128=a^4*v+c^128) :
 v / b^128=(u+(c/b)^128)/a^4:=by
 have nb:=pow_ne_zero 128 bn
 rw[div_pow,div_eq_div_iff nb (pow_ne_zero 4 an),add_mul,div_mul_cancel₀ _ nb,h,
    add_assoc,CharTwo.add_self_eq_zero,add_zero,mul_comm]

theorem z5split67 (J e:K[X]) (en:e≠0) (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5)) :
 Z5.Split (ext (A.terminalY B)) := by
 let j₀:=ext (planeMap J)
 let e₀:=ext (planeMap e)
 let a₀:=ext (planeMap (C A.gamma))
 let y₀:=ext (A.terminalY B)
 have an:=extN5 (C_ne_zero.mpr A.gamma_ne)
 have ee:=extN5 en
 have dy:rationalDerivative y₀=e₀^128:=by
  dsimp only[y₀,e₀]
  rw[z5dy67,dPow,map_pow,map_pow,←pow_mul]
  rfl
 refine ⟨(_root_.map_ne_zero_iff ext (ext).injective).mpr (A.terminalY_ne B),?_,?_,?_⟩
 ·rw[dy]
  exact pow_ne_zero _ ee
 ·intro l sm
  refine ⟨(e₀^(2^(6-l)))^2,Z5.square_zero _,?_⟩
  rw[dy,←pow_mul,←pow_mul,show (2:ℕ)^(6-l)*(2*2^l)=128 by interval_cases l <;> decide]
 intro l sm
 have loc:Ndom*B.den^4=(C A.gamma)^4*alphaY (C A.eta) B.num B.den+(A.secondG B)^4:=B.locator
 rw[gPow,dPow,←pow_mul e,←pow_mul J,show (2:ℕ)^5*4=128 from rfl] at loc
 have h:=congrArg (fun p:K[X]=>ext (planeMap p)) loc
 simp only[map_mul,map_pow,map_add] at h
 have eq:y₀/rationalDerivative y₀=(ext (planeMap Ndom)+(j₀/e₀)^128)/a₀^4:=by
  rw[dy]
  apply ratio5 (a:=a₀) (b:=e₀) (c:=j₀) an ee
  dsimp only[y₀,NativeAlphaData.terminalY,j₀,a₀,e₀]
  rw[dPow]
  exact h
 obtain ⟨low,high,pos,deg,_,rep⟩:=native_locator_power_split (l+1) (by omega)
 have ln:low≠0:=by intro hz;rw[hz,natDegree_zero] at pos;omega
 obtain ⟨t,ht⟩:=IsAlgClosed.exists_pow_nat_eq ((jK A.gamma)^4) (n:=2^(l+1)) (by positivity)
 let c:=algebraMap L[X] EL (C t)
 have hc:c^(2^(l+1))=a₀^4:=by
  change (algebraMap L[X] EL (C t))^_=(ext (algebraMap K[X] E (C A.gamma)))^4
  rw[extend_algebraMap,Polynomial.map_C,←map_pow,←map_pow,ht,map_pow,map_pow]
 let V:=(ext (planeMap high)+(j₀/e₀)^(2^(6-l)))/c
 refine ⟨ext (planeMap low)/a₀^4,V,div_ne_zero (extN5 ln) (pow_ne_zero 4 an),?_,?_,?_⟩
 ·intro x
  rw[ord_div x (extN5 ln) (pow_ne_zero 4 an),ord_pow x an,extended_constant_order,extended_polynomial_order]
  simp
 ·rw[spatialDegree_div (extN5 ln) (pow_ne_zero 4 an),spatialDegree_pow an,
     spatialDegree_extend jK _ (planeN5 ln),spatialDegree_extend jK _ (planeN5 (C_ne_zero.mpr A.gamma_ne))]
  simp only[planeMap,spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,mul_zero,sub_zero]
  rw[pow_succ'] at deg
  exact_mod_cast deg
 ·rw[eq,rep,map_add,map_add,map_pow,map_pow,←pow_mul V,←pow_succ' (2:ℕ)]
  dsimp only[V]
  rw[div_pow _ c,hc,Z5.cancel_pow,←pow_mul (j₀/e₀),show (2:ℕ)^(6-l)*2^(l+1)=128 by interval_cases l <;> decide,
      ←add_div,add_assoc]
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTZ5Locator67
