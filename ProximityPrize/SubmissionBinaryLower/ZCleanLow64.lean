import ProximityPrize.SubmissionBinaryLower.ZFloor65
set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6443Zero
open B6430ZeroMiddleDirect B6430Wall1Hasse2
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401KerDOrders
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407ExteriorNative B6407TerminalResultant B6407ProfileTowerMinors B6407ZeroMiddle
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
open B6407H16Total (nativeExceptional)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
open B6445Zero
variable {F:Type} [Field F] [CharP F 2]

/-! The two low bands can use the outer plan once we bound the degree
of the leading coefficient. Retain the derivative in the short identity
and the order of the shifted quadratic term in the resultant. -/
theorem localBound65 (a c w j d h M n m k r U b f:ℕ)
  (kind:(M=0∧n=0∧m=0∧k=0)∨(M=1∧n=1∧m=0∧k=0)∨
    (M=1∧n=0∧m=1∧k=1)∨(M=1∧n=0∧m=0∧2≤k))
  (low:2*k≤c+1) (dw:a+c≤w+1) (unit:a+c=1→w=0)
  (grad:2*a+10*M+j=5*w+12*n+8*m)
  (ord:f+12*n+7*m=a+11*M+h)
  (der:h+m≤d+1) (dj:M+h+m≤j+1)
  (eq:4*(2*M+a+n+j)+d=4*(h+m+4*n+2*m+w+r))
  (upper:3*a+c≤4*U∨2*a+w+M≤4*U)
  (cost:r≤b∨U≤b+1)
  (res:min (5*a+4*(2*k)) (min (a+4*c+4*b) (c+4*w))≤f):
  12*a≤12*n+16*m+5*h+4*d:=by
 simp only [min_le_iff] at res
 rcases kind with x|x|x|x
 · by_cases sm:a≤3
   · by_cases tiny:h≤7
     · interval_cases h <;> omega
     omega
   omega
 all_goals omega


private theorem shifted65 (a c W M U R u:F[X]) (μ:F) (x:F)
 (mn:μ≠0) (an:a≠0) (cn:c≠0) (wn:W≠0) (mm:M≠0)
 (form:C μ*U^4=a^2*(C μ*(a*c)+W*M)) (er:R=u+U.derivative):
 ∃ i b:ℕ, (3*a.rootMultiplicity x+c.rootMultiplicity x≤4*i ∨
    2*a.rootMultiplicity x+W.rootMultiplicity x+M.rootMultiplicity x≤4*i) ∧
   (R.rootMultiplicity x≤b ∨ i≤b+1) ∧ (X-C x)^b∣u:=by
 let i:=(min (3*a.rootMultiplicity x+c.rootMultiplicity x)
    (2*a.rootMultiplicity x+W.rootMultiplicity x+M.rootMultiplicity x)+3)/4
 have pow:(X-C x)^i∣U:=by
  by_cases z:U=0
  ·rw[z];exact dvd_zero _
  have neq:=mul_ne_zero (C_ne_zero.mpr mn) (pow_ne_zero 4 z)
  have rhs:a^2*(C μ*(a*c)+W*M)≠0:=form ▸ neq
  have sm:=right_ne_zero_of_mul rhs
  have val:=congrArg (rootMultiplicity x) form
  rw[rootMultiplicity_mul neq,rootMultiplicity_C_ne_zero _ mn,
    rootMultiplicity_pow_eq _ z,rootMultiplicity_mul rhs,rootMultiplicity_pow_eq _ an] at val
  have le:min (a.rootMultiplicity x+c.rootMultiplicity x) (W.rootMultiplicity x+M.rootMultiplicity x)≤
    (C μ*(a*c)+W*M).rootMultiplicity x:=by
   rw[le_rootMultiplicity_iff sm]
   apply dvd_add
   ·apply dvd_mul_of_dvd_right
    rw[←le_rootMultiplicity_iff (mul_ne_zero an cn),rootMultiplicity_mul (mul_ne_zero an cn)]
    exact min_le_left _ _
   ·rw[←le_rootMultiplicity_iff (mul_ne_zero wn mm),rootMultiplicity_mul (mul_ne_zero wn mm)]
    exact min_le_right _ _
  rw[←le_rootMultiplicity_iff z]
  unfold i
  omega
 let b:=min (R.rootMultiplicity x) (i-1)
 refine ⟨i,b,by unfold i;omega,by unfold b;omega,?_⟩
 obtain ⟨p,hp⟩:=pow
 have der:(X-C x)^(i-1)∣U.derivative:=by
  rw[hp,←hasseDeriv_one];exact order43_loss x p i 1
 rw[show u=R-U.derivative by rw[er,add_sub_cancel_right]]
 exact dvd_sub ((pow_dvd_pow _ (min_le_left _ _)).trans (pow_rootMultiplicity_dvd R x))
   ((pow_dvd_pow _ (min_le_right _ _)).trans der)

/-- Pointwise charge for all roots, including roots off the evaluation domain. -/
theorem point65 [IsAlgClosed F] (a c W M P V u l n m H d v:F[X]) (μ:F) (x:F)
  (mn:μ≠0) (dn:d≠0) (an:a≠0) (cn:c≠0) (wn:W≠0) (_pn:P≠0)
  (M0:M≠0) (nn:n≠0) (mm:m≠0) (hn:H≠0) (simple:∀ y,m.rootMultiplicity y≤1)
  (normal:C μ*(a*c*d^4)=W*M*d^4+C μ*(a^2*v^4))
  (fr:P=a*V^4+c*W^4) (grad:(a*c).derivative=W)
  (factor:P*n^12*m^7=a*M^11*H)
  (vp:V=a*l+c*u) (ud:u.derivative=0) (ld:l.derivative=0)
  (tr:Finset F) (hit:∀ y∈tr,16≤(H*m).rootMultiplicity y)
  (sz:(H*m).natDegree<M.natDegree)
  (space:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+128*tr.card)

  (bd:(H*m).derivative≠0)
  (k:ℕ) (kind:(M.rootMultiplicity x=0∧n.rootMultiplicity x=0∧m.rootMultiplicity x=0∧k=0)∨
    (M.rootMultiplicity x=1∧n.rootMultiplicity x=1∧m.rootMultiplicity x=0∧k=0)∨
    (M.rootMultiplicity x=1∧n.rootMultiplicity x=0∧m.rootMultiplicity x=1∧k=1)∨
    (M.rootMultiplicity x=1∧n.rootMultiplicity x=0∧m.rootMultiplicity x=0∧2≤k))
  (low:2*k≤c.rootMultiplicity x+1)
  (dw:a.rootMultiplicity x+c.rootMultiplicity x-1≤W.rootMultiplicity x)
  (unit:a.rootMultiplicity x+c.rootMultiplicity x=1→W.rootMultiplicity x=0)
  (ord:P.rootMultiplicity x+12*n.rootMultiplicity x+7*m.rootMultiplicity x=
    a.rootMultiplicity x+11*M.rootMultiplicity x+H.rootMultiplicity x)
  (res:∀ b:ℕ,(X-C x)^b∣u→min (5*a.rootMultiplicity x+4*(2*k))
    (min (a.rootMultiplicity x+4*c.rootMultiplicity x+4*b) (c.rootMultiplicity x+4*W.rootMultiplicity x))≤P.rootMultiplicity x):
  12*a.rootMultiplicity x≤12*n.rootMultiplicity x+16*m.rootMultiplicity x+
    5*H.rootMultiplicity x+4*(H*m).derivative.rootMultiplicity x:=by
 obtain ⟨U,md,form⟩:=short_clear60 a c M W d v μ mn wn dn grad normal
 obtain ⟨A,rel,ae⟩:=short_root60 a c M W P V n m H U μ mn M0 md fr grad factor form
 have dl:=short_derive60 a c M W V n m U A u l rel grad vp ud ld
 let B:=H*m
 let J:=(M*B).derivative
 have b0:B≠0:=mul_ne_zero hn mm
 have an0:A≠0:=by
  intro e
  apply mul_ne_zero (pow_ne_zero 4 (mul_ne_zero an nn)) bd
  rw[←ae,e,zero_pow (by decide:4≠0),mul_zero]
 have jg:a^2*M^10*J=W^5*n^12*m^8:=z43_gradient a c M W P V n m H fr grad factor
 have nn0:=mul_ne_zero (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)) (pow_ne_zero 8 mm)
 have jn:J≠0:=fun e=>nn0 (by rw[←jg,e,mul_zero])
 have ev:=short_zero60 M B A a n m J W (u+U.derivative) μ mn md rfl jn wn M0 an nn mm simple ae dl jg tr hit sz space

 let R:=u+U.derivative
 have rn:R≠0:=by
  intro z
  change u+U.derivative=0 at z
  rw[z,mul_zero,mul_zero] at ev
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 M0) an0) jn ev
 obtain ⟨i,b,upper,cost,dvd⟩:=shifted65 a c W M U R u μ x mn an cn wn M0 form rfl
 have w0:=mul_ne_zero (mul_ne_zero (pow_ne_zero 4 nn) (pow_ne_zero 2 mm)) wn
 have eq:=congrArg (fun p:F[X]=>p.rootMultiplicity x) ev
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 M0) an0) jn),
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 M0) an0),rootMultiplicity_pow_eq _ M0,
  rootMultiplicity_mul (mul_ne_zero b0 (mul_ne_zero w0 rn)),rootMultiplicity_mul (mul_ne_zero w0 rn),
  rootMultiplicity_mul w0,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 nn) (pow_ne_zero 2 mm)),
  rootMultiplicity_pow_eq _ nn,rootMultiplicity_pow_eq _ mm,rootMultiplicity_mul b0] at eq
 have ao:=congrArg (fun p:F[X]=>p.rootMultiplicity x) ae
 rw[rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr mn) (pow_ne_zero 4 an0)),
  rootMultiplicity_C_ne_zero _ mn,rootMultiplicity_pow_eq _ an0,
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 (mul_ne_zero an nn)) bd),
  rootMultiplicity_pow_eq _ (mul_ne_zero an nn),rootMultiplicity_mul (mul_ne_zero an nn)] at ao
 have jo:=congrArg (fun p:F[X]=>p.rootMultiplicity x) jg
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)) jn),
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)),
  rootMultiplicity_mul nn0,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)),
  rootMultiplicity_pow_eq _ an,rootMultiplicity_pow_eq _ M0,rootMultiplicity_pow_eq _ wn,
  rootMultiplicity_pow_eq _ nn,rootMultiplicity_pow_eq _ mm] at jo
 have dB:=der_order48 B x bd
 have dJ:=der_order48 (M*B) x jn
 rw[rootMultiplicity_mul (mul_ne_zero M0 b0),rootMultiplicity_mul b0] at dJ
 rw[rootMultiplicity_mul b0] at dB
 change _ - 1 ≤ (H*m).derivative.rootMultiplicity x at dB
 change _ + J.rootMultiplicity x = _ at jo
 change _ - 1 ≤ J.rootMultiplicity x at dJ
 change _ = _ + (_ + R.rootMultiplicity x) at eq
 refine localBound65 _ _ _ (J.rootMultiplicity x) _ _ _ _ _ _ _ _ _ _ kind low
   (by omega) unit (by omega) ord (by omega) (by omega) ?_ upper cost (res b dvd)
 clear * - eq ao
 omega
end ProximityPrize.SubmissionBinaryLower.B6443Zero
end
