import ProximityPrize.SubmissionBinaryLower.BetaMarkedRows6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedMomentReceipts6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedLocalReceipts6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407BetaMarked

open B6407GradedShear B6401ContactKerD B6402LocalMoments
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2800000

def affineWeight (n₀ n₁ E f : ℤ) : ℤ := 27647117299-3500*(n₀+n₁+E)+184*f

def affineMargin (t n₀ n₁ n₃ E f tau : ℤ) : ℤ :=
  -343890054421+1369897*t+3028826*n₀+1514289*n₁-1509084*n₃+20*E+3045*f-162912*tau

/-- The exact three tests supplied to the corrected rational price model. -/
def AffinePass (t n₀ n₁ n₃ E f tau : ℤ) : Prop :=
  0≤1170598549-3500*n₀-3500*n₁-3500*E+184*f-4850*tau ∧
  0≤1170598550-t-3500*n₀-3500*n₁-3500*E+184*f-4849*tau ∧
  0<affineMargin t n₀ n₁ n₃ E f tau

def sourcePart (q h : ℕ) (W tau : ℤ) : ℤ :=
  let T : ℤ := 900000000*q
  (W+1)*((T+1)*98955051-q*1249282783875-h*19019903075)-
    (T+1)*1309966455160464450+q*20340247330636932723150+h*455222039228436713450-
    tau*((T+1)*19019903075-q*434134047074325-h*46128024344325)

def cofactorPart (q H h : ℕ) (W WF tau : ℤ) : ℤ :=
  let T : ℤ := 900000000*q
  (W-WF+2)*((T-H+1)*98915252-q*1248533043319-h*19008141825)-
    (T-H+1)*1309180296102917002+q*20324025717805774988894+h*454850854103572782750-
    tau*((T-H+1)*19008141825-q*433780056962125-h*46089996299425)

def affineDebt (q H : ℕ) (n₀ n₁ n₃ nReg f : ℤ) : ℤ :=
  let T : ℕ := 900000000*q
  let c := primaryCost q T H 6850 2
  let a := primaryCost q T H 6850 1
  2097152*c+n₀*(primaryCost q T H 6850 0-c)+n₁*(a-c)+
    n₃*(primaryCost q T H 8600 3-c)+nReg*(primaryCost q T H 8600 2-c)+
    f*(primaryCost q T H 6942 1-a)+
    nReg*17150000*((T:ℤ)+4850*H+1)+f*(1835400*((T:ℤ)+1)+11776072266*H)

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
      rank_6850_4850,moment_6850_4850,rank_6942_4850,moment_6942_4850,rank_8600_4850,moment_8600_4850,
      rank_6850_4849,moment_6850_4849,rank_6849_4849,moment_6849_4849,rank_6941_4849,moment_6941_4849,
      rank_6848_4849,moment_6848_4849,rank_8598_4849,moment_8598_4849,rank_8597_4849,moment_8597_4849] <;>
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
