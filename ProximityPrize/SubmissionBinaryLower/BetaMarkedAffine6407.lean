import ProximityPrize.SubmissionBinaryLower.BetaMarkedRows6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedMomentReceipts6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedLocalReceipts6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407BetaMarked

open B6407GradedShear B6401ContactKerD B6402LocalMoments
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2800000

def affineWeight (n₀ n₁ E f : ℤ) : ℤ := 27261982261-3354*(n₀+n₁+E)+184*f

def affineMargin (t n₀ n₁ n₃ E f tau : ℤ) : ℤ :=
  -343726864050+1363823*t+3062315*n₀+1531030*n₁-1548125*n₃+19*E+1644*f-169801*tau

/-- The exact three tests supplied to the corrected rational price model. -/
def AffinePass (t n₀ n₁ n₃ E f tau : ℤ) : Prop :=
  0≤1201747786-3354*n₀-3354*n₁-3354*E+184*f-4953*tau ∧
  0≤1201747787-t-3354*n₀-3354*n₁-3354*E+184*f-4952*tau ∧
  0<affineMargin t n₀ n₁ n₃ E f tau

def sourcePart (q h : ℕ) (W tau : ℤ) : ℤ :=
  let T : ℤ := 895180800*q
  (W+1)*((T+1)*98579604-q*1224974807931-h*20257473233)-
    (T+1)*1284477715118500194+q*19584180982894516656686+h*475315217059624816856-
    tau*((T+1)*20257473233-q*453296418766941-h*50172701430241)

def cofactorPart (q H h : ℕ) (W WF tau : ℤ) : ℤ :=
  let T : ℤ := 895180800*q
  (W-WF+2)*((T-H+1)*98539893-q*1224234999384-h*20245207128)-
    (T-H+1)*1283701970518933980+q*19568416671415255499872+h*474931880122153735870-
    tau*((T-H+1)*20245207128-q*452930839768568-h*50132198749880)

def affineDebt (q H : ℕ) (n₀ n₁ n₃ nReg f : ℤ) : ℤ :=
  let T : ℕ := 895180800*q
  let c := primaryCost q T H 6823 2
  let a := primaryCost q T H 6823 1
  2097152*c+n₀*(primaryCost q T H 6823 0-c)+n₁*(a-c)+
    n₃*(primaryCost q T H 8500 3-c)+nReg*(primaryCost q T H 8500 2-c)+
    f*(primaryCost q T H 6915 1-a)+
    nReg*15981810*((T:ℤ)+4953*H+1)+f*(1873304*((T:ℤ)+1)+11833305742*H)

def rawMargin (q H h : ℕ) (t n₀ n₁ n₃ E f tau : ℤ) : ℤ :=
  let W := affineWeight n₀ n₁ E f
  sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau-
    2*affineDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f

attribute [local irreducible] rankKerD localMoment

private theorem corners (q : ℕ) (hq : q=1 ∨ q=2) (c : Fin 3)
    (t n₀ n₁ n₃ E f tau : ℤ)
    (zt : 0≤t) (z₀ : 0≤n₀) (z₁ : 0≤n₁) (z₃ : 0≤n₃) (zE : 0≤E) (zf : 0≤f) (zd : 0≤tau)
    (positive : 0<affineMargin t n₀ n₁ n₃ E f tau) :
    0<rawMargin q (![5*q,106*q,106*q] c) (![0,0,101*q] c) t n₀ n₁ n₃ E f tau := by
  unfold affineMargin at positive
  rcases hq with rfl|rfl <;> fin_cases c <;>
    norm_num [rawMargin,sourcePart,cofactorPart,affineDebt,affineWeight,primaryCost,
      rank_6823_4953,moment_6823_4953,rank_6915_4953,moment_6915_4953,rank_8500_4953,moment_8500_4953,
      rank_6823_4952,moment_6823_4952,rank_6822_4952,moment_6822_4952,rank_6914_4952,moment_6914_4952,
      rank_6821_4952,moment_6821_4952,rank_8498_4952,moment_8498_4952,rank_8497_4952,moment_8497_4952] <;>
    linarith only [zt,z₀,z₁,z₃,zE,zf,zd,positive]

theorem raw_margin_positive (q H h : ℕ) (hq : q=1 ∨ q=2)
    (lo : 5*q≤H) (hi : H≤106*q) (seed : h+5*q≤H)
    (t n₀ n₁ n₃ E f tau : ℤ)
    (zt : 0≤t) (z₀ : 0≤n₀) (z₁ : 0≤n₁) (z₃ : 0≤n₃) (zE : 0≤E) (zf : 0≤f) (zd : 0≤tau)
    (positive : 0<affineMargin t n₀ n₁ n₃ E f tau) :
    0<rawMargin q H h t n₀ n₁ n₃ E f tau := by
  have p₀ := corners q hq 0 t n₀ n₁ n₃ E f tau zt z₀ z₁ z₃ zE zf zd positive
  have p₁ := corners q hq 1 t n₀ n₁ n₃ E f tau zt z₀ z₁ z₃ zE zf zd positive
  have p₂ := corners q hq 2 t n₀ n₁ n₃ E f tau zt z₀ z₁ z₃ zE zf zd positive
  change 0<rawMargin q (5*q) 0 t n₀ n₁ n₃ E f tau at p₀
  change 0<rawMargin q (106*q) 0 t n₀ n₁ n₃ E f tau at p₁
  change 0<rawMargin q (106*q) (101*q) t n₀ n₁ n₃ E f tau at p₂
  have eq : 101*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E f tau =
      (106*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E f tau+
      ((H:ℤ)-5*q-h)*rawMargin q (106*q) 0 t n₀ n₁ n₃ E f tau+
      h*rawMargin q (106*q) (101*q) t n₀ n₁ n₃ E f tau := by
    unfold rawMargin sourcePart cofactorPart affineDebt primaryCost
    push_cast
    ring
  have qp : 0<q := by omega
  have a : 0≤106*(q:ℤ)-H := by omega
  have b : 0≤(H:ℤ)-5*q-h := by omega
  have c : 0≤(h:ℤ) := by omega
  by_contra! bad
  have left := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤101*(q:ℤ)) bad
  rcases (show 0<106*(q:ℤ)-H ∨ 0<(H:ℤ)-5*q-h ∨ 0<(h:ℤ) by omega) with e|e|e
  · have ap := mul_pos e p₀
    have bp := mul_nonneg b p₁.le
    have cp := mul_nonneg c p₂.le
    omega
  · have ap := mul_nonneg a p₀.le
    have bp := mul_pos e p₁
    have cp := mul_nonneg c p₂.le
    omega
  · have ap := mul_nonneg a p₀.le
    have bp := mul_nonneg b p₁.le
    have cp := mul_pos e p₂
    omega

end ProximityPrize.SubmissionBinaryLower.B6407BetaMarked
