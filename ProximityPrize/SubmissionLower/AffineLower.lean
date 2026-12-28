import ProximityPrize.SubmissionLower.Fee
import ProximityPrize.SubmissionLower.ElevenR2C20
import ProximityPrize.SubmissionLower.ElevenR3C20
import ProximityPrize.SubmissionLower.AffineGrade8R2
import ProximityPrize.SubmissionLower.AffineGrade8R3
import ProximityPrize.SubmissionLower.WideNineR3
import ProximityPrize.SubmissionLower.AffineGrade9R3Q9G6
import ProximityPrize.SubmissionLower.AffineGrade9R3Q8strong
import ProximityPrize.SubmissionLower.AffineBand10R3
import ProximityPrize.SubmissionLower.TenTwentyNine3
import ProximityPrize.SubmissionLower.AffineGrade10R3G6
import ProximityPrize.SubmissionLower.AffineGrade10R3Q9
import ProximityPrize.SubmissionLower.AffineGrade10R3Q8Q9
import ProximityPrize.SubmissionLower.AffineGrade10R3Mid9
import ProximityPrize.SubmissionLower.AffineGrade10R3WideG510
import ProximityPrize.SubmissionLower.FullElevenR3
import ProximityPrize.SubmissionLower.AffineGrade11R3FourthG1
import ProximityPrize.SubmissionLower.HighElevenR3
import ProximityPrize.SubmissionLower.EarlyElevenR3
import ProximityPrize.SubmissionLower.GradeSixteen3
import ProximityPrize.SubmissionLower.Stair15R3
import ProximityPrize.SubmissionLower.Stair20R3
import ProximityPrize.SubmissionLower.Stair25R3
import ProximityPrize.SubmissionLower.Strong20R3
import ProximityPrize.SubmissionLower.Strong25R3
import ProximityPrize.SubmissionLower.Tall15R3
import ProximityPrize.SubmissionLower.Tall25R3
import ProximityPrize.SubmissionLower.AffineGrade14R3
import ProximityPrize.SubmissionLower.AffineGrade15R3

set_option linter.all false
set_option Elab.async false

set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Swell.Affine
open Aster71.Bevel.Tilt
theorem gradesMid2_10 (L g h : ℕ) (Q : ℕ → ℕ)
    (hl : 1441781≤L) (hu : L<3031849) (gl : 2≤g) (gu : g≤3)
    (hd : h≤1007) (p : License 11 2 10 L g h Q) :
    Ticket 11 2 10 L g h Q := by
  by_contra hn
  by_cases lu1520000 : L<1520000
  ·
    have xdirGrade_2_266301050000000010_1441781_1640000 : ¬(1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_2_266301050000000010_1441781_1640000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_2453296810_1441781_1520000 : ¬(1533310+8*h ≤ Q 8) := by
      intro hx
      apply hn
      refine dirGrade_2_2453296810_1441781_1520000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1533310+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_30435690000000000000000010_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_30435690000000000000000010_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hearly := p.early (by decide) (by omega) hl
    omega
  by_cases lu1525500 : L<1525500
  ·
    have xdirGrade_2_266301050000000010_1441781_1640000 : ¬(1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_2_266301050000000010_1441781_1640000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_2579111210_1520000_1580000 : ¬(1611944+8*h ≤ Q 8) := by
      intro hx
      apply hn
      refine dirGrade_2_2579111210_1520000_1580000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1611944+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_30435690000000000000000010_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_30435690000000000000000010_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_29435306000000002453296810_1520000_1525500 : ¬(1533310+8*h ≤ Q 8 ∧ 1839706+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_29435306000000002453296810_1520000_1525500.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1533310+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hearly := p.early (by decide) (by omega) hl
    have hlate := p.late (by decide) (by omega) hl
    omega
  by_cases lu1565000 : L<1565000
  ·
    have xdirGrade_2_266301050000000010_1441781_1640000 : ¬(1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_2_266301050000000010_1441781_1640000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_2579111210_1520000_1580000 : ¬(1611944+8*h ≤ Q 8) := by
      intro hx
      apply hn
      refine dirGrade_2_2579111210_1520000_1580000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1611944+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_3361349929435306260295612453296810_1525500_1565000 : ¬(1533310+8*h ≤ Q 8 ∧ 1626847+9*h ≤ Q 9 ∧ 1839706+10*h ≤ Q 10 ∧ 2100843+11*h ≤ Q 11) := by
      intro hx
      apply hn
      refine dirGrade_2_3361349929435306260295612453296810_1525500_1565000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1533310+8*h ≤ Q 8; omega
      · change 1626847+9*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 2100843+11*h ≤ Q 11; omega
    have xdirGrade_2_30435690000000000000000010_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_30435690000000000000000010_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_29435306000000002516551210_1525500_1565000 : ¬(1572844+8*h ≤ Q 8 ∧ 1839706+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_29435306000000002516551210_1525500_1565000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1572844+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_30068042000000000000000010_1525500_1575000 : ¬(1879252+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_30068042000000000000000010_1525500_1575000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1879252+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hearly := p.early (by decide) (by omega) hl
    have hlate := p.late (by decide) (by omega) hl
    have hfour := p.four (by decide) (by omega)
    have hplain := p.plain (by decide) (by omega)
    omega
  by_cases lu1575000 : L<1575000
  ·
    have xdirGrade_2_266301050000000010_1441781_1640000 : ¬(1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_2_266301050000000010_1441781_1640000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_2579111210_1520000_1580000 : ¬(1611944+8*h ≤ Q 8) := by
      intro hx
      apply hn
      refine dirGrade_2_2579111210_1520000_1580000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1611944+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_30435690000000000000000010_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_30435690000000000000000010_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_3361349929435306260295612453296810_1565000_1575000 : ¬(1533310+8*h ≤ Q 8 ∧ 1626847+9*h ≤ Q 9 ∧ 1839706+10*h ≤ Q 10 ∧ 2100843+11*h ≤ Q 11) := by
      intro hx
      apply hn
      refine dirGrade_2_3361349929435306260295612453296810_1565000_1575000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1533310+8*h ≤ Q 8; omega
      · change 1626847+9*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 2100843+11*h ≤ Q 11; omega
    have xdirGrade_2_29435306000000002516551210_1565000_1575000 : ¬(1572844+8*h ≤ Q 8 ∧ 1839706+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_29435306000000002516551210_1565000_1575000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1572844+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_30068042000000000000000010_1525500_1575000 : ¬(1879252+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_30068042000000000000000010_1525500_1575000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1879252+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hearly := p.early (by decide) (by omega) hl
    have hlate := p.late (by decide) (by omega) hl
    have hfour := p.four (by decide) (by omega)
    have hplain := p.plain (by decide) (by omega)
    omega
  by_cases lu1580000 : L<1580000
  ·
    have xdirGrade_2_266301050000000010_1441781_1640000 : ¬(1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_2_266301050000000010_1441781_1640000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_2579111210_1520000_1580000 : ¬(1611944+8*h ≤ Q 8) := by
      intro hx
      apply hn
      refine dirGrade_2_2579111210_1520000_1580000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1611944+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_30435690000000000000000010_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_30435690000000000000000010_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_29435306000000000000000010_1575000_1665000 : ¬(1839706+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_29435306000000000000000010_1575000_1665000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hlate := p.late (by decide) (by omega) hl
    omega
  by_cases lu1600000 : L<1600000
  ·
    have xdirGrade_2_266301050000000010_1441781_1640000 : ¬(1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_2_266301050000000010_1441781_1640000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_30435690000000000000000010_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_30435690000000000000000010_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_29435306000000000000000010_1575000_1665000 : ¬(1839706+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_29435306000000000000000010_1575000_1665000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_2579111210_1580000_1600000 : ¬(1611944+8*h ≤ Q 8) := by
      intro hx
      apply hn
      refine dirGrade_2_2579111210_1580000_1600000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1611944+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hlate := p.late (by decide) (by omega) hl
    omega
  by_cases lu1640000 : L<1640000
  ·
    have xdirGrade_2_266301050000000010_1441781_1640000 : ¬(1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_2_266301050000000010_1441781_1640000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_30435690000000000000000010_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_30435690000000000000000010_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_29295594260295610000000010_1600000_1665000 : ¬(1626847+9*h ≤ Q 9 ∧ 1830974+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_29295594260295610000000010_1600000_1665000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1626847+9*h ≤ Q 9; omega
      · change 1830974+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_29435306000000000000000010_1575000_1665000 : ¬(1839706+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_29435306000000000000000010_1575000_1665000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hlow := p.low (by decide) (by omega)
    have heleven := p.eleven (by decide) (by omega)
    omega
  by_cases lu1665000 : L<1665000
  ·
    have xdirGrade_2_30435690000000000000000010_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_30435690000000000000000010_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_29295594260295610000000010_1600000_1665000 : ¬(1626847+9*h ≤ Q 9 ∧ 1830974+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_29295594260295610000000010_1600000_1665000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1626847+9*h ≤ Q 9; omega
      · change 1830974+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_29435306000000000000000010_1575000_1665000 : ¬(1839706+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_29435306000000000000000010_1575000_1665000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_266301050000000010_1640000_1665000 : ¬(1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_2_266301050000000010_1640000_1665000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hlow := p.low (by decide) (by omega)
    have heleven := p.eleven (by decide) (by omega)
    omega
  by_cases lu1700000 : L<1700000
  ·
    have xdirGrade_2_28526890000000000000000010_1665000_1740000 : ¬(1782930+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_28526890000000000000000010_1665000_1740000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1782930+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_267510010000000010_1665000_1740000 : ¬(1671937+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_2_267510010000000010_1665000_1740000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1671937+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_30435690000000000000000010_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_30435690000000000000000010_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hhigh := p.high (by decide) (by omega)
    omega
  by_cases lu1740000 : L<1740000
  ·
    have xdirGrade_2_28526890000000000000000010_1665000_1740000 : ¬(1782930+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_28526890000000000000000010_1665000_1740000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1782930+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_267510010000000010_1665000_1740000 : ¬(1671937+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_2_267510010000000010_1665000_1740000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1671937+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hhigh := p.high (by decide) (by omega)
    omega
  by_cases lu3031849 : L<3031849
  ·
    have xdirGrade_2_10_1740000_3031849 : ¬(True) := by
      intro hx
      apply hn
      refine dirGrade_2_10_1740000_3031849.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    contradiction
  omega
theorem gradesMid2_20 (L g h : ℕ) (Q : ℕ → ℕ)
    (hl : 1441781≤L) (hu : L<3031849) (gl : 2≤g) (gu : g≤3)
    (hd : h≤1007) (p : License 11 2 20 L g h Q) :
    Ticket 11 2 20 L g h Q := by
  by_contra hn
  by_cases lu1520000 : L<1520000
  ·
    have xdirGrade_2_266301050000000020_1441781_1640000 : ¬(1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_2_266301050000000020_1441781_1640000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_30435690000000000000000020_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_30435690000000000000000020_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_2453296820_1441781_1520000 : ¬(1533310+8*h ≤ Q 8) := by
      intro hx
      apply hn
      refine dirGrade_2_2453296820_1441781_1520000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1533310+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hearly := p.early (by decide) (by omega) hl
    omega
  by_cases lu1525500 : L<1525500
  ·
    have xdirGrade_2_266301050000000020_1441781_1640000 : ¬(1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_2_266301050000000020_1441781_1640000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_29435306000000002453296820_1520000_1525500 : ¬(1533310+8*h ≤ Q 8 ∧ 1839706+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_29435306000000002453296820_1520000_1525500.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1533310+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_30435690000000000000000020_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_30435690000000000000000020_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_2579111220_1520000_1580000 : ¬(1611944+8*h ≤ Q 8) := by
      intro hx
      apply hn
      refine dirGrade_2_2579111220_1520000_1580000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1611944+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hearly := p.early (by decide) (by omega) hl
    have hlate := p.late (by decide) (by omega) hl
    omega
  by_cases lu1565000 : L<1565000
  ·
    have xdirGrade_2_266301050000000020_1441781_1640000 : ¬(1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_2_266301050000000020_1441781_1640000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_30068042000000000000000020_1525500_1575000 : ¬(1879252+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_30068042000000000000000020_1525500_1575000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1879252+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_29435306000000002516551220_1525500_1565000 : ¬(1572844+8*h ≤ Q 8 ∧ 1839706+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_29435306000000002516551220_1525500_1565000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1572844+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_3361349929435306260295612453296820_1525500_1565000 : ¬(1533310+8*h ≤ Q 8 ∧ 1626847+9*h ≤ Q 9 ∧ 1839706+10*h ≤ Q 10 ∧ 2100843+11*h ≤ Q 11) := by
      intro hx
      apply hn
      refine dirGrade_2_3361349929435306260295612453296820_1525500_1565000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1533310+8*h ≤ Q 8; omega
      · change 1626847+9*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 2100843+11*h ≤ Q 11; omega
    have xdirGrade_2_30435690000000000000000020_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_30435690000000000000000020_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_2579111220_1520000_1580000 : ¬(1611944+8*h ≤ Q 8) := by
      intro hx
      apply hn
      refine dirGrade_2_2579111220_1520000_1580000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1611944+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hearly := p.early (by decide) (by omega) hl
    have hlate := p.late (by decide) (by omega) hl
    have hfour := p.four (by decide) (by omega)
    have hplain := p.plain (by decide) (by omega)
    omega
  by_cases lu1575000 : L<1575000
  ·
    have xdirGrade_2_266301050000000020_1441781_1640000 : ¬(1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_2_266301050000000020_1441781_1640000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_30068042000000000000000020_1525500_1575000 : ¬(1879252+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_30068042000000000000000020_1525500_1575000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1879252+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_3361349929435306260295612453296820_1565000_1575000 : ¬(1533310+8*h ≤ Q 8 ∧ 1626847+9*h ≤ Q 9 ∧ 1839706+10*h ≤ Q 10 ∧ 2100843+11*h ≤ Q 11) := by
      intro hx
      apply hn
      refine dirGrade_2_3361349929435306260295612453296820_1565000_1575000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1533310+8*h ≤ Q 8; omega
      · change 1626847+9*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 2100843+11*h ≤ Q 11; omega
    have xdirGrade_2_30435690000000000000000020_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_30435690000000000000000020_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_2579111220_1520000_1580000 : ¬(1611944+8*h ≤ Q 8) := by
      intro hx
      apply hn
      refine dirGrade_2_2579111220_1520000_1580000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1611944+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_29435306000000002516551220_1565000_1575000 : ¬(1572844+8*h ≤ Q 8 ∧ 1839706+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_29435306000000002516551220_1565000_1575000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1572844+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hearly := p.early (by decide) (by omega) hl
    have hlate := p.late (by decide) (by omega) hl
    have hfour := p.four (by decide) (by omega)
    have hplain := p.plain (by decide) (by omega)
    omega
  by_cases lu1580000 : L<1580000
  ·
    have xdirGrade_2_266301050000000020_1441781_1640000 : ¬(1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_2_266301050000000020_1441781_1640000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_29435306000000000000000020_1575000_1665000 : ¬(1839706+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_29435306000000000000000020_1575000_1665000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_30435690000000000000000020_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_30435690000000000000000020_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_2579111220_1520000_1580000 : ¬(1611944+8*h ≤ Q 8) := by
      intro hx
      apply hn
      refine dirGrade_2_2579111220_1520000_1580000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1611944+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hlate := p.late (by decide) (by omega) hl
    omega
  by_cases lu1600000 : L<1600000
  ·
    have xdirGrade_2_266301050000000020_1441781_1640000 : ¬(1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_2_266301050000000020_1441781_1640000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_2579111220_1580000_1600000 : ¬(1611944+8*h ≤ Q 8) := by
      intro hx
      apply hn
      refine dirGrade_2_2579111220_1580000_1600000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1611944+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_29435306000000000000000020_1575000_1665000 : ¬(1839706+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_29435306000000000000000020_1575000_1665000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_30435690000000000000000020_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_30435690000000000000000020_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hlate := p.late (by decide) (by omega) hl
    omega
  by_cases lu1640000 : L<1640000
  ·
    have xdirGrade_2_266301050000000020_1441781_1640000 : ¬(1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_2_266301050000000020_1441781_1640000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_29435306000000000000000020_1575000_1665000 : ¬(1839706+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_29435306000000000000000020_1575000_1665000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_30435690000000000000000020_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_30435690000000000000000020_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_29295594260295610000000020_1600000_1665000 : ¬(1626847+9*h ≤ Q 9 ∧ 1830974+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_29295594260295610000000020_1600000_1665000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1626847+9*h ≤ Q 9; omega
      · change 1830974+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hlow := p.low (by decide) (by omega)
    have heleven := p.eleven (by decide) (by omega)
    omega
  by_cases lu1665000 : L<1665000
  ·
    have xdirGrade_2_266301050000000020_1640000_1665000 : ¬(1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_2_266301050000000020_1640000_1665000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_29435306000000000000000020_1575000_1665000 : ¬(1839706+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_29435306000000000000000020_1575000_1665000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_30435690000000000000000020_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_30435690000000000000000020_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_29295594260295610000000020_1600000_1665000 : ¬(1626847+9*h ≤ Q 9 ∧ 1830974+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_29295594260295610000000020_1600000_1665000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1626847+9*h ≤ Q 9; omega
      · change 1830974+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hlow := p.low (by decide) (by omega)
    have heleven := p.eleven (by decide) (by omega)
    omega
  by_cases lu1700000 : L<1700000
  ·
    have xdirGrade_2_30435690000000000000000020_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_30435690000000000000000020_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_267510010000000020_1665000_1740000 : ¬(1671937+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_2_267510010000000020_1665000_1740000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1671937+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_28526890000000000000000020_1665000_1740000 : ¬(1782930+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_28526890000000000000000020_1665000_1740000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1782930+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hhigh := p.high (by decide) (by omega)
    omega
  by_cases lu1740000 : L<1740000
  ·
    have xdirGrade_2_267510010000000020_1665000_1740000 : ¬(1671937+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_2_267510010000000020_1665000_1740000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1671937+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_2_28526890000000000000000020_1665000_1740000 : ¬(1782930+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_2_28526890000000000000000020_1665000_1740000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1782930+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hhigh := p.high (by decide) (by omega)
    omega
  by_cases lu3031849 : L<3031849
  ·
    have xdirGrade_2_20_1740000_3031849 : ¬(True) := by
      intro hx
      apply hn
      refine dirGrade_2_20_1740000_3031849.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    contradiction
  omega
theorem gradesMid3_10 (L g h : ℕ) (Q : ℕ → ℕ)
    (hl : 1441781≤L) (hu : L<3031849) (gl : 2≤g) (gu : g≤3)
    (hd : h≤1007) (p : License 11 3 10 L g h Q) :
    Ticket 11 3 10 L g h Q := by
  by_contra hn
  by_cases lu1520000 : L<1520000
  ·
    have xdirGrade_3_266301050000000010_1441781_1640000 : ¬(1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_3_266301050000000010_1441781_1640000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_30435690000000000000000010_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_30435690000000000000000010_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_2453296810_1441781_1520000 : ¬(1533310+8*h ≤ Q 8) := by
      intro hx
      apply hn
      refine dirGrade_3_2453296810_1441781_1520000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1533310+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hearly := p.early (by decide) (by omega) hl
    omega
  by_cases lu1525500 : L<1525500
  ·
    have xdirGrade_3_266301050000000010_1441781_1640000 : ¬(1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_3_266301050000000010_1441781_1640000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_30435690000000000000000010_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_30435690000000000000000010_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_2579111210_1520000_1580000 : ¬(1611944+8*h ≤ Q 8) := by
      intro hx
      apply hn
      refine dirGrade_3_2579111210_1520000_1580000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1611944+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_29435306000000002453296810_1520000_1525500 : ¬(1533310+8*h ≤ Q 8 ∧ 1839706+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_29435306000000002453296810_1520000_1525500.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1533310+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hearly := p.early (by decide) (by omega) hl
    have hlate := p.late (by decide) (by omega) hl
    omega
  by_cases lu1565000 : L<1565000
  ·
    have xdirGrade_3_266301050000000010_1441781_1640000 : ¬(1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_3_266301050000000010_1441781_1640000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_3361349929435306260295612453296810_1525500_1565000 : ¬(1533310+8*h ≤ Q 8 ∧ 1626847+9*h ≤ Q 9 ∧ 1839706+10*h ≤ Q 10 ∧ 2100843+11*h ≤ Q 11) := by
      intro hx
      apply hn
      refine dirGrade_3_3361349929435306260295612453296810_1525500_1565000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1533310+8*h ≤ Q 8; omega
      · change 1626847+9*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 2100843+11*h ≤ Q 11; omega
    have xdirGrade_3_30435690000000000000000010_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_30435690000000000000000010_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_2579111210_1520000_1580000 : ¬(1611944+8*h ≤ Q 8) := by
      intro hx
      apply hn
      refine dirGrade_3_2579111210_1520000_1580000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1611944+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_29435306000000002516551210_1525500_1565000 : ¬(1572844+8*h ≤ Q 8 ∧ 1839706+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_29435306000000002516551210_1525500_1565000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1572844+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_30068042000000000000000010_1525500_1575000 : ¬(1879252+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_30068042000000000000000010_1525500_1575000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1879252+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hearly := p.early (by decide) (by omega) hl
    have hlate := p.late (by decide) (by omega) hl
    have hfour := p.four (by decide) (by omega)
    have hplain := p.plain (by decide) (by omega)
    omega
  by_cases lu1575000 : L<1575000
  ·
    have xdirGrade_3_266301050000000010_1441781_1640000 : ¬(1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_3_266301050000000010_1441781_1640000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_30435690000000000000000010_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_30435690000000000000000010_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_29435306000000002516551210_1565000_1575000 : ¬(1572844+8*h ≤ Q 8 ∧ 1839706+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_29435306000000002516551210_1565000_1575000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1572844+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_2579111210_1520000_1580000 : ¬(1611944+8*h ≤ Q 8) := by
      intro hx
      apply hn
      refine dirGrade_3_2579111210_1520000_1580000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1611944+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_30068042000000000000000010_1525500_1575000 : ¬(1879252+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_30068042000000000000000010_1525500_1575000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1879252+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_3361349929435306260295612453296810_1565000_1575000 : ¬(1533310+8*h ≤ Q 8 ∧ 1626847+9*h ≤ Q 9 ∧ 1839706+10*h ≤ Q 10 ∧ 2100843+11*h ≤ Q 11) := by
      intro hx
      apply hn
      refine dirGrade_3_3361349929435306260295612453296810_1565000_1575000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1533310+8*h ≤ Q 8; omega
      · change 1626847+9*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 2100843+11*h ≤ Q 11; omega
    have hearly := p.early (by decide) (by omega) hl
    have hlate := p.late (by decide) (by omega) hl
    have hfour := p.four (by decide) (by omega)
    have hplain := p.plain (by decide) (by omega)
    omega
  by_cases lu1580000 : L<1580000
  ·
    have xdirGrade_3_266301050000000010_1441781_1640000 : ¬(1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_3_266301050000000010_1441781_1640000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_30435690000000000000000010_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_30435690000000000000000010_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_29435306000000000000000010_1575000_1665000 : ¬(1839706+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_29435306000000000000000010_1575000_1665000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_2579111210_1520000_1580000 : ¬(1611944+8*h ≤ Q 8) := by
      intro hx
      apply hn
      refine dirGrade_3_2579111210_1520000_1580000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1611944+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hlate := p.late (by decide) (by omega) hl
    omega
  by_cases lu1600000 : L<1600000
  ·
    have xdirGrade_3_266301050000000010_1441781_1640000 : ¬(1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_3_266301050000000010_1441781_1640000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_30435690000000000000000010_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_30435690000000000000000010_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_2579111210_1580000_1600000 : ¬(1611944+8*h ≤ Q 8) := by
      intro hx
      apply hn
      refine dirGrade_3_2579111210_1580000_1600000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1611944+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_29435306000000000000000010_1575000_1665000 : ¬(1839706+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_29435306000000000000000010_1575000_1665000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hlate := p.late (by decide) (by omega) hl
    omega
  by_cases lu1640000 : L<1640000
  ·
    have xdirGrade_3_266301050000000010_1441781_1640000 : ¬(1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_3_266301050000000010_1441781_1640000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_30435690000000000000000010_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_30435690000000000000000010_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_29435306000000000000000010_1575000_1665000 : ¬(1839706+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_29435306000000000000000010_1575000_1665000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_29295594260295610000000010_1600000_1665000 : ¬(1626847+9*h ≤ Q 9 ∧ 1830974+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_29295594260295610000000010_1600000_1665000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1626847+9*h ≤ Q 9; omega
      · change 1830974+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hlow := p.low (by decide) (by omega)
    have heleven := p.eleven (by decide) (by omega)
    omega
  by_cases lu1665000 : L<1665000
  ·
    have xdirGrade_3_30435690000000000000000010_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_30435690000000000000000010_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_29435306000000000000000010_1575000_1665000 : ¬(1839706+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_29435306000000000000000010_1575000_1665000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_29295594260295610000000010_1600000_1665000 : ¬(1626847+9*h ≤ Q 9 ∧ 1830974+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_29295594260295610000000010_1600000_1665000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1626847+9*h ≤ Q 9; omega
      · change 1830974+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_266301050000000010_1640000_1665000 : ¬(1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_3_266301050000000010_1640000_1665000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hlow := p.low (by decide) (by omega)
    have heleven := p.eleven (by decide) (by omega)
    omega
  by_cases lu1700000 : L<1700000
  ·
    have xdirGrade_3_30435690000000000000000010_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_30435690000000000000000010_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_267510010000000010_1665000_1740000 : ¬(1671937+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_3_267510010000000010_1665000_1740000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1671937+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_28526890000000000000000010_1665000_1740000 : ¬(1782930+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_28526890000000000000000010_1665000_1740000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1782930+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hhigh := p.high (by decide) (by omega)
    omega
  by_cases lu1740000 : L<1740000
  ·
    have xdirGrade_3_267510010000000010_1665000_1740000 : ¬(1671937+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_3_267510010000000010_1665000_1740000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1671937+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_28526890000000000000000010_1665000_1740000 : ¬(1782930+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_28526890000000000000000010_1665000_1740000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1782930+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hhigh := p.high (by decide) (by omega)
    omega
  by_cases lu3031849 : L<3031849
  ·
    have xdirGrade_3_10_1740000_3031849 : ¬(True) := by
      intro hx
      apply hn
      refine dirGrade_3_10_1740000_3031849.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    contradiction
  omega
theorem gradesMid3_20 (L g h : ℕ) (Q : ℕ → ℕ)
    (hl : 1441781≤L) (hu : L<3031849) (gl : 2≤g) (gu : g≤3)
    (hd : h≤1007) (p : License 11 3 20 L g h Q) :
    Ticket 11 3 20 L g h Q := by
  by_contra hn
  by_cases lu1520000 : L<1520000
  ·
    have xdirGrade_3_266301050000000020_1441781_1640000 : ¬(1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_3_266301050000000020_1441781_1640000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_2453296820_1441781_1520000 : ¬(1533310+8*h ≤ Q 8) := by
      intro hx
      apply hn
      refine dirGrade_3_2453296820_1441781_1520000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1533310+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_30435690000000000000000020_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_30435690000000000000000020_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hearly := p.early (by decide) (by omega) hl
    omega
  by_cases lu1525500 : L<1525500
  ·
    have xdirGrade_3_266301050000000020_1441781_1640000 : ¬(1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_3_266301050000000020_1441781_1640000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_2579111220_1520000_1580000 : ¬(1611944+8*h ≤ Q 8) := by
      intro hx
      apply hn
      refine dirGrade_3_2579111220_1520000_1580000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1611944+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_30435690000000000000000020_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_30435690000000000000000020_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_29435306000000002453296820_1520000_1525500 : ¬(1533310+8*h ≤ Q 8 ∧ 1839706+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_29435306000000002453296820_1520000_1525500.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1533310+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hearly := p.early (by decide) (by omega) hl
    have hlate := p.late (by decide) (by omega) hl
    omega
  by_cases lu1565000 : L<1565000
  ·
    have xdirGrade_3_266301050000000020_1441781_1640000 : ¬(1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_3_266301050000000020_1441781_1640000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_29435306000000002516551220_1525500_1565000 : ¬(1572844+8*h ≤ Q 8 ∧ 1839706+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_29435306000000002516551220_1525500_1565000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1572844+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_2579111220_1520000_1580000 : ¬(1611944+8*h ≤ Q 8) := by
      intro hx
      apply hn
      refine dirGrade_3_2579111220_1520000_1580000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1611944+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_3361349929435306260295612453296820_1525500_1565000 : ¬(1533310+8*h ≤ Q 8 ∧ 1626847+9*h ≤ Q 9 ∧ 1839706+10*h ≤ Q 10 ∧ 2100843+11*h ≤ Q 11) := by
      intro hx
      apply hn
      refine dirGrade_3_3361349929435306260295612453296820_1525500_1565000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1533310+8*h ≤ Q 8; omega
      · change 1626847+9*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 2100843+11*h ≤ Q 11; omega
    have xdirGrade_3_30435690000000000000000020_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_30435690000000000000000020_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_30068042000000000000000020_1525500_1575000 : ¬(1879252+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_30068042000000000000000020_1525500_1575000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1879252+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hearly := p.early (by decide) (by omega) hl
    have hlate := p.late (by decide) (by omega) hl
    have hfour := p.four (by decide) (by omega)
    have hplain := p.plain (by decide) (by omega)
    omega
  by_cases lu1575000 : L<1575000
  ·
    have xdirGrade_3_266301050000000020_1441781_1640000 : ¬(1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_3_266301050000000020_1441781_1640000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_29435306000000002516551220_1565000_1575000 : ¬(1572844+8*h ≤ Q 8 ∧ 1839706+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_29435306000000002516551220_1565000_1575000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1572844+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_2579111220_1520000_1580000 : ¬(1611944+8*h ≤ Q 8) := by
      intro hx
      apply hn
      refine dirGrade_3_2579111220_1520000_1580000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1611944+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_30435690000000000000000020_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_30435690000000000000000020_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_3361349929435306260295612453296820_1565000_1575000 : ¬(1533310+8*h ≤ Q 8 ∧ 1626847+9*h ≤ Q 9 ∧ 1839706+10*h ≤ Q 10 ∧ 2100843+11*h ≤ Q 11) := by
      intro hx
      apply hn
      refine dirGrade_3_3361349929435306260295612453296820_1565000_1575000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1533310+8*h ≤ Q 8; omega
      · change 1626847+9*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 2100843+11*h ≤ Q 11; omega
    have xdirGrade_3_30068042000000000000000020_1525500_1575000 : ¬(1879252+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_30068042000000000000000020_1525500_1575000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1879252+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hearly := p.early (by decide) (by omega) hl
    have hlate := p.late (by decide) (by omega) hl
    have hfour := p.four (by decide) (by omega)
    have hplain := p.plain (by decide) (by omega)
    omega
  by_cases lu1580000 : L<1580000
  ·
    have xdirGrade_3_266301050000000020_1441781_1640000 : ¬(1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_3_266301050000000020_1441781_1640000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_2579111220_1520000_1580000 : ¬(1611944+8*h ≤ Q 8) := by
      intro hx
      apply hn
      refine dirGrade_3_2579111220_1520000_1580000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1611944+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_29435306000000000000000020_1575000_1665000 : ¬(1839706+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_29435306000000000000000020_1575000_1665000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_30435690000000000000000020_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_30435690000000000000000020_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hlate := p.late (by decide) (by omega) hl
    omega
  by_cases lu1600000 : L<1600000
  ·
    have xdirGrade_3_266301050000000020_1441781_1640000 : ¬(1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_3_266301050000000020_1441781_1640000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_2579111220_1580000_1600000 : ¬(1611944+8*h ≤ Q 8) := by
      intro hx
      apply hn
      refine dirGrade_3_2579111220_1580000_1600000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1611944+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_29435306000000000000000020_1575000_1665000 : ¬(1839706+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_29435306000000000000000020_1575000_1665000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_30435690000000000000000020_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_30435690000000000000000020_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hlate := p.late (by decide) (by omega) hl
    omega
  by_cases lu1640000 : L<1640000
  ·
    have xdirGrade_3_266301050000000020_1441781_1640000 : ¬(1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_3_266301050000000020_1441781_1640000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_29435306000000000000000020_1575000_1665000 : ¬(1839706+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_29435306000000000000000020_1575000_1665000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_30435690000000000000000020_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_30435690000000000000000020_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_29295594260295610000000020_1600000_1665000 : ¬(1626847+9*h ≤ Q 9 ∧ 1830974+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_29295594260295610000000020_1600000_1665000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1626847+9*h ≤ Q 9; omega
      · change 1830974+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hlow := p.low (by decide) (by omega)
    have heleven := p.eleven (by decide) (by omega)
    omega
  by_cases lu1665000 : L<1665000
  ·
    have xdirGrade_3_29435306000000000000000020_1575000_1665000 : ¬(1839706+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_29435306000000000000000020_1575000_1665000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1839706+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_30435690000000000000000020_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_30435690000000000000000020_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_29295594260295610000000020_1600000_1665000 : ¬(1626847+9*h ≤ Q 9 ∧ 1830974+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_29295594260295610000000020_1600000_1665000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1626847+9*h ≤ Q 9; omega
      · change 1830974+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_266301050000000020_1640000_1665000 : ¬(1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_3_266301050000000020_1640000_1665000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hlow := p.low (by decide) (by omega)
    have heleven := p.eleven (by decide) (by omega)
    omega
  by_cases lu1700000 : L<1700000
  ·
    have xdirGrade_3_30435690000000000000000020_1441781_1700000 : ¬(1902230+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_30435690000000000000000020_1441781_1700000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1902230+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_28526890000000000000000020_1665000_1740000 : ¬(1782930+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_28526890000000000000000020_1665000_1740000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1782930+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_267510010000000020_1665000_1740000 : ¬(1671937+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_3_267510010000000020_1665000_1740000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1671937+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hhigh := p.high (by decide) (by omega)
    omega
  by_cases lu1740000 : L<1740000
  ·
    have xdirGrade_3_28526890000000000000000020_1665000_1740000 : ¬(1782930+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine dirGrade_3_28526890000000000000000020_1665000_1740000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1782930+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xdirGrade_3_267510010000000020_1665000_1740000 : ¬(1671937+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine dirGrade_3_267510010000000020_1665000_1740000.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1671937+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hhigh := p.high (by decide) (by omega)
    omega
  by_cases lu3031849 : L<3031849
  ·
    have xdirGrade_3_20_1740000_3031849 : ¬(True) := by
      intro hx
      apply hn
      refine dirGrade_3_20_1740000_3031849.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    contradiction
  omega
theorem buy8_2_15
    : Route 8 2 15 := by
  exact grade_a8_2_15.route (by decide)
theorem buy8_2_25
    : Route 8 2 25 := by
  exact grade_a8_2_25.route (by decide)
theorem buy8_3_15
    : Route 8 3 15 := by
  exact grade_a8_3_15.route (by decide)
theorem buy8_3_25
    : Route 8 3 25 := by
  exact grade_a8_3_25.route (by decide)
theorem buy9_2_15
    : Route 9 2 15 := by
  intro L g h Q hl hu hg h6 hd p
  by_contra hn
  have cvgrade_a9_2_15_q8 : GradeRegion 9 6 2 2516551215 1179639 2675161 0 6 := by
    intro j m h1 h2 h3 h4
    exact grade_a9_2_15_q8 j m (by omega) (by omega) (by simp [gradeFloor,firstSlope]) h4
  by_cases h5 : g≤5
  ·
    have xgrade_a9_2_15_q9_low : ¬(1700937+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine grade_a9_2_15_q9_low.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1700937+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xcvgrade_a9_2_15_q8 : ¬(1572844+8*h ≤ Q 8) := by
      intro hx
      apply hn
      refine cvgrade_a9_2_15_q8.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1572844+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hrise := p.rise (by decide) (by omega)
    omega
  have xgrade_a9_2_15_q9_g6 : ¬(1673113+9*h ≤ Q 9) := by
    intro hx
    apply hn
    refine grade_a9_2_15_q9_g6.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
    · change 0+0*h ≤ Q 8; omega
    · change 1673113+9*h ≤ Q 9; omega
    · change 0+0*h ≤ Q 10; omega
    · change 0+0*h ≤ Q 11; omega
  have xcvgrade_a9_2_15_q8 : ¬(1572844+8*h ≤ Q 8) := by
    intro hx
    apply hn
    refine cvgrade_a9_2_15_q8.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
    · change 1572844+8*h ≤ Q 8; omega
    · change 0+0*h ≤ Q 9; omega
    · change 0+0*h ≤ Q 10; omega
    · change 0+0*h ≤ Q 11; omega
  have hrise := p.rise (by decide) (by omega)
  omega
theorem buy9_2_25
    : Route 9 2 25 := by
  intro L g h Q hl hu hg h6 hd p
  by_contra hn
  by_cases h5 : g≤5
  ·
    have xgrade_a9_2_252410012516551225 : ¬(1572844+8*h ≤ Q 8 ∧ 1577562+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine grade_a9_2_252410012516551225.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1572844+8*h ≤ Q 8; omega
      · change 1577562+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xgrade_a9_2_267698170000000025 : ¬(1673113+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine grade_a9_2_267698170000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1673113+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hspare := p.spare (by decide) (by omega)
    have hninth := p.ninth (by decide) (by omega)
    omega
  exact hn ⟨25,⟨by decide,Or.inl (by decide)⟩,grade_a9_2_25 L g (by omega) (by omega) (by omega) (by omega)⟩
theorem buy9_3_15
    : Route 9 3 15 := by
  intro L g h Q hl hu hg h6 hd p
  by_contra hn
  have cvgrade_a9_3_15_q8 : GradeRegion 9 6 3 2516551215 1179639 2675161 0 6 := by
    intro j m h1 h2 h3 h4
    exact grade_a9_3_15_q8 j m (by omega) (by omega) (by simp [gradeFloor,firstSlope]) h4
  by_cases h5 : g≤5
  ·
    have xgrade_a9_3_15_q9_low : ¬(1700937+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine grade_a9_3_15_q9_low.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1700937+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xcvgrade_a9_3_15_q8 : ¬(1572844+8*h ≤ Q 8) := by
      intro hx
      apply hn
      refine cvgrade_a9_3_15_q8.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1572844+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hrise := p.rise (by decide) (by omega)
    omega
  have xgrade_a9_3_15_q9_g6 : ¬(1673113+9*h ≤ Q 9) := by
    intro hx
    apply hn
    refine grade_a9_3_15_q9_g6.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
    · change 0+0*h ≤ Q 8; omega
    · change 1673113+9*h ≤ Q 9; omega
    · change 0+0*h ≤ Q 10; omega
    · change 0+0*h ≤ Q 11; omega
  have xcvgrade_a9_3_15_q8 : ¬(1572844+8*h ≤ Q 8) := by
    intro hx
    apply hn
    refine cvgrade_a9_3_15_q8.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
    · change 1572844+8*h ≤ Q 8; omega
    · change 0+0*h ≤ Q 9; omega
    · change 0+0*h ≤ Q 10; omega
    · change 0+0*h ≤ Q 11; omega
  have hrise := p.rise (by decide) (by omega)
  omega
theorem buy9_3_25
    : Route 9 3 25 := by
  intro L g h Q hl hu hg h6 hd p
  by_contra hn
  by_cases h5 : g≤5
  ·
    have xgrade_a9_3_252410012516551225 : ¬(1572844+8*h ≤ Q 8 ∧ 1577562+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine grade_a9_3_252410012516551225.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1572844+8*h ≤ Q 8; omega
      · change 1577562+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xgrade_a9_3_267698170000000025 : ¬(1673113+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine grade_a9_3_267698170000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1673113+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hspare := p.spare (by decide) (by omega)
    have hninth := p.ninth (by decide) (by omega)
    omega
  exact hn ⟨25,⟨by decide,Or.inl (by decide)⟩,grade_a9_3_25 L g (by omega) (by omega) (by omega) (by omega)⟩
theorem buy10_2_15
    : Route 10 2 15 := by
  intro L g h Q hl hu hg h6 hd p
  by_contra hn
  have cvgrade_a10_2_15_q9 : GradeRegion 10 6 2 272306490000000015 1310710 2853505 0 6 := by
    intro j m h1 h2 h3 h4
    exact grade_a10_2_15_q9 j m (by omega) (by omega) (by simp [gradeFloor,firstSlope]) h4
  have cvgrade_a10_2_15_q10 : GradeRegion 10 6 2 31038890000000000000000015 1310710 2853505 0 6 := by
    intro j m h1 h2 h3 h4
    exact grade_a10_2_15_q10 j m (by omega) (by omega) (by simp [gradeFloor,firstSlope]) h4
  have cvgrade_a10_2_15_q89 : GradeRegion 10 6 2 267698172393242415 1310710 2853505 0 6 := by
    intro j m h1 h2 h3 h4
    exact grade_a10_2_15_q89 j m (by omega) (by omega) (by simp [gradeFloor,firstSlope]) h4
  by_cases h4 : g≤4
  ·
    have xgrade_a10_2_15_q810_low : ¬(1572844+8*h ≤ Q 8 ∧ 1830974+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine grade_a10_2_15_q810_low.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1572844+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1830974+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xgrade_a10_2_15_q89_low : ¬(1572844+8*h ≤ Q 8 ∧ 1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine grade_a10_2_15_q89_low.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1572844+8*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xcvgrade_a10_2_15_q9 : ¬(1701915+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine cvgrade_a10_2_15_q9.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1701915+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xcvgrade_a10_2_15_q10 : ¬(1939930+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine cvgrade_a10_2_15_q10.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1939930+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xcvgrade_a10_2_15_q89 : ¬(1495776+8*h ≤ Q 8 ∧ 1673113+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine cvgrade_a10_2_15_q89.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1495776+8*h ≤ Q 8; omega
      · change 1673113+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hspare := p.spare (by decide) (by omega)
    have hten := p.ten (by decide) (by omega)
    have heleven := p.eleven (by decide) (by omega)
    omega
  by_cases h5 : g=5
  ·
    have xgrade_a10_2_15_q89_g5 : ¬(1572844+8*h ≤ Q 8 ∧ 1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine grade_a10_2_15_q89_g5.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1572844+8*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xgrade_a10_2_15_q810_g5 : ¬(1572844+8*h ≤ Q 8 ∧ 1830974+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine grade_a10_2_15_q810_g5.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1572844+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1830974+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xcvgrade_a10_2_15_q9 : ¬(1701915+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine cvgrade_a10_2_15_q9.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1701915+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xcvgrade_a10_2_15_q10 : ¬(1939930+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine cvgrade_a10_2_15_q10.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1939930+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xcvgrade_a10_2_15_q89 : ¬(1495776+8*h ≤ Q 8 ∧ 1673113+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine cvgrade_a10_2_15_q89.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1495776+8*h ≤ Q 8; omega
      · change 1673113+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hspare := p.spare (by decide) (by omega)
    have hten := p.ten (by decide) (by omega)
    have heleven := p.eleven (by decide) (by omega)
    omega
  have xgrade_a10_2_15_q8_g6 : ¬(1572844+8*h ≤ Q 8) := by
    intro hx
    apply hn
    refine grade_a10_2_15_q8_g6.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
    · change 1572844+8*h ≤ Q 8; omega
    · change 0+0*h ≤ Q 9; omega
    · change 0+0*h ≤ Q 10; omega
    · change 0+0*h ≤ Q 11; omega
  have xcvgrade_a10_2_15_q9 : ¬(1701915+9*h ≤ Q 9) := by
    intro hx
    apply hn
    refine cvgrade_a10_2_15_q9.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
    · change 0+0*h ≤ Q 8; omega
    · change 1701915+9*h ≤ Q 9; omega
    · change 0+0*h ≤ Q 10; omega
    · change 0+0*h ≤ Q 11; omega
  have xcvgrade_a10_2_15_q10 : ¬(1939930+10*h ≤ Q 10) := by
    intro hx
    apply hn
    refine cvgrade_a10_2_15_q10.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
    · change 0+0*h ≤ Q 8; omega
    · change 0+0*h ≤ Q 9; omega
    · change 1939930+10*h ≤ Q 10; omega
    · change 0+0*h ≤ Q 11; omega
  have xcvgrade_a10_2_15_q89 : ¬(1495776+8*h ≤ Q 8 ∧ 1673113+9*h ≤ Q 9) := by
    intro hx
    apply hn
    refine cvgrade_a10_2_15_q89.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
    · change 1495776+8*h ≤ Q 8; omega
    · change 1673113+9*h ≤ Q 9; omega
    · change 0+0*h ≤ Q 10; omega
    · change 0+0*h ≤ Q 11; omega
  have hspare := p.spare (by decide) (by omega)
  have hten := p.ten (by decide) (by omega)
  omega
theorem buy10_2_26
    : Route 10 2 26 := by
  exact grade_a10_2_26.route (by decide)
theorem buy10_2_27
    : Route 10 2 27 := by
  exact grade_a10_2_27.route (by decide)
theorem buy10_2_28
    : Route 10 2 28 := by
  exact grade_a10_2_28.route (by decide)
theorem buy10_2_29
    : Route 10 2 29 := by
  exact grade_a10_2_29.route (by decide)
theorem buy10_3_15
    : Route 10 3 15 := by
  intro L g h Q hl hu hg h6 hd p
  by_contra hn
  have cvgrade_a10_3_15_q9 : GradeRegion 10 6 3 272306490000000015 1310710 2853505 0 6 := by
    intro j m h1 h2 h3 h4
    exact grade_a10_3_15_q9 j m (by omega) (by omega) (by simp [gradeFloor,firstSlope]) h4
  have cvgrade_a10_3_15_q10 : GradeRegion 10 6 3 31038890000000000000000015 1310710 2853505 0 6 := by
    intro j m h1 h2 h3 h4
    exact grade_a10_3_15_q10 j m (by omega) (by omega) (by simp [gradeFloor,firstSlope]) h4
  have cvgrade_a10_3_15_q89 : GradeRegion 10 6 3 267698172393242415 1310710 2853505 0 6 := by
    intro j m h1 h2 h3 h4
    exact grade_a10_3_15_q89 j m (by omega) (by omega) (by simp [gradeFloor,firstSlope]) h4
  by_cases h4 : g≤4
  ·
    have xgrade_a10_3_15_q810_low : ¬(1572844+8*h ≤ Q 8 ∧ 1830974+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine grade_a10_3_15_q810_low.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1572844+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1830974+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xgrade_a10_3_15_q89_low : ¬(1572844+8*h ≤ Q 8 ∧ 1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine grade_a10_3_15_q89_low.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1572844+8*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xcvgrade_a10_3_15_q9 : ¬(1701915+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine cvgrade_a10_3_15_q9.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1701915+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xcvgrade_a10_3_15_q10 : ¬(1939930+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine cvgrade_a10_3_15_q10.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1939930+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xcvgrade_a10_3_15_q89 : ¬(1495776+8*h ≤ Q 8 ∧ 1673113+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine cvgrade_a10_3_15_q89.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1495776+8*h ≤ Q 8; omega
      · change 1673113+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hspare := p.spare (by decide) (by omega)
    have hten := p.ten (by decide) (by omega)
    have heleven := p.eleven (by decide) (by omega)
    omega
  by_cases h5 : g=5
  ·
    have xgrade_a10_3_15_q89_g5 : ¬(1572844+8*h ≤ Q 8 ∧ 1664381+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine grade_a10_3_15_q89_g5.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1572844+8*h ≤ Q 8; omega
      · change 1664381+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xgrade_a10_3_15_q810_g5 : ¬(1572844+8*h ≤ Q 8 ∧ 1830974+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine grade_a10_3_15_q810_g5.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1572844+8*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1830974+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xcvgrade_a10_3_15_q9 : ¬(1701915+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine cvgrade_a10_3_15_q9.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1701915+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xcvgrade_a10_3_15_q10 : ¬(1939930+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine cvgrade_a10_3_15_q10.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1939930+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xcvgrade_a10_3_15_q89 : ¬(1495776+8*h ≤ Q 8 ∧ 1673113+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine cvgrade_a10_3_15_q89.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 1495776+8*h ≤ Q 8; omega
      · change 1673113+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hspare := p.spare (by decide) (by omega)
    have hten := p.ten (by decide) (by omega)
    have heleven := p.eleven (by decide) (by omega)
    omega
  have xgrade_a10_3_15_q8_g6 : ¬(1572844+8*h ≤ Q 8) := by
    intro hx
    apply hn
    refine grade_a10_3_15_q8_g6.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
    · change 1572844+8*h ≤ Q 8; omega
    · change 0+0*h ≤ Q 9; omega
    · change 0+0*h ≤ Q 10; omega
    · change 0+0*h ≤ Q 11; omega
  have xcvgrade_a10_3_15_q9 : ¬(1701915+9*h ≤ Q 9) := by
    intro hx
    apply hn
    refine cvgrade_a10_3_15_q9.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
    · change 0+0*h ≤ Q 8; omega
    · change 1701915+9*h ≤ Q 9; omega
    · change 0+0*h ≤ Q 10; omega
    · change 0+0*h ≤ Q 11; omega
  have xcvgrade_a10_3_15_q10 : ¬(1939930+10*h ≤ Q 10) := by
    intro hx
    apply hn
    refine cvgrade_a10_3_15_q10.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
    · change 0+0*h ≤ Q 8; omega
    · change 0+0*h ≤ Q 9; omega
    · change 1939930+10*h ≤ Q 10; omega
    · change 0+0*h ≤ Q 11; omega
  have xcvgrade_a10_3_15_q89 : ¬(1495776+8*h ≤ Q 8 ∧ 1673113+9*h ≤ Q 9) := by
    intro hx
    apply hn
    refine cvgrade_a10_3_15_q89.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
    · change 1495776+8*h ≤ Q 8; omega
    · change 1673113+9*h ≤ Q 9; omega
    · change 0+0*h ≤ Q 10; omega
    · change 0+0*h ≤ Q 11; omega
  have hspare := p.spare (by decide) (by omega)
  have hten := p.ten (by decide) (by omega)
  omega
theorem buy10_3_26
    : Route 10 3 26 := by
  exact grade_a10_3_26.route (by decide)
theorem buy10_3_27
    : Route 10 3 27 := by
  exact grade_a10_3_27.route (by decide)
theorem buy10_3_28
    : Route 10 3 28 := by
  exact grade_a10_3_28.route (by decide)
theorem buy10_3_29
    : Route 10 3 29 := by
  exact grade_a10_3_29.route (by decide)
theorem buy11_2_10
    : Route 11 2 10 := by
  intro L g h Q hl hu hg h6 hd p
  by_contra hn
  have hb := p.light (by decide) (by decide)
  by_cases h0 : g=0
  ·
    exact hn ⟨10,⟨by decide,Or.inl (by decide)⟩,grade_a11_2_10_g0 L g (by omega) (by omega) (by omega) (by omega)⟩
  by_cases h1 : g=1
  ·
    exact hn ⟨10,⟨by decide,Or.inl (by decide)⟩,grade_a11_2_10_g1 L g (by omega) (by omega) (by omega) (by omega)⟩
  exact hn (gradesMid2_10 L g h Q hl (by omega) (by omega) hb hd p)
theorem buy11_2_11
    : Route 11 2 11 := by
  intro L g h Q hl hu hg h6 hd p
  by_contra hn
  have hb := p.full (by decide) (by decide)
  have xgrade_a11_2_29575018000000000000000011 : ¬(1848438+10*h ≤ Q 10) := by
    intro hx
    apply hn
    refine grade_a11_2_29575018000000000000000011.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
    · change 0+0*h ≤ Q 8; omega
    · change 0+0*h ≤ Q 9; omega
    · change 1848438+10*h ≤ Q 10; omega
    · change 0+0*h ≤ Q 11; omega
  omega
theorem buy11_2_13
    : Route 11 2 13 := by
  intro L g h Q hl hu hg h6 hd p
  by_contra hn
  have hb := p.light (by decide) (by decide)
  exact hn ⟨13,⟨by decide,Or.inl (by decide)⟩,grade_a11_2_13 L g (by omega) (by omega) (by omega) (by omega)⟩
theorem buy11_2_20
    : Route 11 2 20 := by
  intro L g h Q hl hu hg h6 hd p
  by_contra hn
  have hb := p.light (by decide) (by decide)
  by_cases h0 : g=0
  ·
    exact hn ⟨20,⟨by decide,Or.inl (by decide)⟩,grade_a11_2_20_g0 L g (by omega) (by omega) (by omega) (by omega)⟩
  by_cases h1 : g=1
  ·
    exact hn ⟨20,⟨by decide,Or.inl (by decide)⟩,grade_a11_2_20_g1 L g (by omega) (by omega) (by omega) (by omega)⟩
  exact hn (gradesMid2_20 L g h Q hl (by omega) (by omega) hb hd p)
theorem buy11_2_21
    : Route 11 2 21 := by
  intro L g h Q hl hu hg h6 hd p
  by_contra hn
  have hb := p.full (by decide) (by decide)
  have xgrade_a11_2_29575018000000000000000021 : ¬(1848438+10*h ≤ Q 10) := by
    intro hx
    apply hn
    refine grade_a11_2_29575018000000000000000021.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
    · change 0+0*h ≤ Q 8; omega
    · change 0+0*h ≤ Q 9; omega
    · change 1848438+10*h ≤ Q 10; omega
    · change 0+0*h ≤ Q 11; omega
  omega
theorem buy11_2_23
    : Route 11 2 23 := by
  intro L g h Q hl hu hg h6 hd p
  by_contra hn
  have hb := p.light (by decide) (by decide)
  exact hn ⟨23,⟨by decide,Or.inl (by decide)⟩,grade_a11_2_23 L g (by omega) (by omega) (by omega) (by omega)⟩
theorem buy11_2_15
    : Route 11 2 15 := by
  intro L g h Q hl hu hg h6 hd p
  by_contra hn
  have hb := p.dark (by decide) (by decide)
  by_cases h4 : g=4
  ·
    by_cases hL : L<1680000
    ·
      have xgrade_a11_2_278550010000000015 : ¬(1740937+9*h ≤ Q 9) := by
        intro hx
        apply hn
        refine grade_a11_2_278550010000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1740937+9*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a11_2_266301050000000015 : ¬(1664381+9*h ≤ Q 9) := by
        intro hx
        apply hn
        refine grade_a11_2_266301050000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1664381+9*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a11_2_29310890000000000000000015 : ¬(1831930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a11_2_29310890000000000000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 0+0*h ≤ Q 9; omega
        · change 1831930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have heleven := p.eleven (by decide) (by omega)
      have htwenty := p.twenty (by decide) (by omega)
      omega
    have xgrade_a11_2_278550010000000015 : ¬(1740937+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine grade_a11_2_278550010000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1740937+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xgrade_a11_2_27908474000000000000000015Mid : ¬(1744279+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine grade_a11_2_27908474000000000000000015Mid.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1744279+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have htall := p.tall (by decide) (by omega)
    have hdiff := p.diff
    omega
  by_cases h5 : g=5
  ·
    have xgrade_a11_2_278550010000000015 : ¬(1740937+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine grade_a11_2_278550010000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1740937+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xgrade_a11_2_27908474000000000000000015 : ¬(1744279+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine grade_a11_2_27908474000000000000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1744279+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have htall := p.tall (by decide) (by omega)
    have hdiff := p.diff
    omega
  exact hn ⟨15,⟨by decide,Or.inl (by decide)⟩,grade_a11_2_15 L g (by omega) (by omega) (by omega) (by omega)⟩
theorem buy11_2_25
    : Route 11 2 25 := by
  intro L g h Q hl hu hg h6 hd p
  by_contra hn
  have hb := p.dark (by decide) (by decide)
  by_cases h4 : g=4
  ·
    by_cases hL : L<1680000
    ·
      have xgrade_a11_2_278550010000000025 : ¬(1740937+9*h ≤ Q 9) := by
        intro hx
        apply hn
        refine grade_a11_2_278550010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1740937+9*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a11_2_270550010000000025 : ¬(1690937+9*h ≤ Q 9) := by
        intro hx
        apply hn
        refine grade_a11_2_270550010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1690937+9*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a11_2_28334890263830010000000025 : ¬(1648937+9*h ≤ Q 9 ∧ 1770930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a11_2_28334890263830010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1648937+9*h ≤ Q 9; omega
        · change 1770930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a11_2_29310890000000000000000025 : ¬(1831930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a11_2_29310890000000000000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 0+0*h ≤ Q 9; omega
        · change 1831930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have heleven := p.eleven (by decide) (by omega)
      have htwenty := p.twenty (by decide) (by omega)
      omega
    have xgrade_a11_2_278550010000000025 : ¬(1740937+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine grade_a11_2_278550010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1740937+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xgrade_a11_2_27908474000000000000000025Mid : ¬(1744279+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine grade_a11_2_27908474000000000000000025Mid.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1744279+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have htall := p.tall (by decide) (by omega)
    have hdiff := p.diff
    omega
  by_cases h5 : g=5
  ·
    have xgrade_a11_2_278550010000000025 : ¬(1740937+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine grade_a11_2_278550010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1740937+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xgrade_a11_2_27908474000000000000000025 : ¬(1744279+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine grade_a11_2_27908474000000000000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1744279+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have htall := p.tall (by decide) (by omega)
    have hdiff := p.diff
    omega
  exact hn ⟨25,⟨by decide,Or.inl (by decide)⟩,grade_a11_2_25 L g (by omega) (by omega) (by omega) (by omega)⟩
theorem buy11_3_10
    : Route 11 3 10 := by
  intro L g h Q hl hu hg h6 hd p
  by_contra hn
  have hb := p.light (by decide) (by decide)
  by_cases h0 : g=0
  ·
    exact hn ⟨10,⟨by decide,Or.inl (by decide)⟩,grade_a11_3_10_g0 L g (by omega) (by omega) (by omega) (by omega)⟩
  by_cases h1 : g=1
  ·
    exact hn ⟨10,⟨by decide,Or.inl (by decide)⟩,grade_a11_3_10_g1 L g (by omega) (by omega) (by omega) (by omega)⟩
  exact hn (gradesMid3_10 L g h Q hl (by omega) (by omega) hb hd p)
theorem buy11_3_11
    : Route 11 3 11 := by
  intro L g h Q hl hu hg h6 hd p
  by_contra hn
  have hb := p.full (by decide) (by decide)
  have xgrade_a11_3_29575018000000000000000011 : ¬(1848438+10*h ≤ Q 10) := by
    intro hx
    apply hn
    refine grade_a11_3_29575018000000000000000011.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
    · change 0+0*h ≤ Q 8; omega
    · change 0+0*h ≤ Q 9; omega
    · change 1848438+10*h ≤ Q 10; omega
    · change 0+0*h ≤ Q 11; omega
  omega
theorem buy11_3_13
    : Route 11 3 13 := by
  intro L g h Q hl hu hg h6 hd p
  by_contra hn
  have hb := p.light (by decide) (by decide)
  exact hn ⟨13,⟨by decide,Or.inl (by decide)⟩,grade_a11_3_13 L g (by omega) (by omega) (by omega) (by omega)⟩
theorem buy11_3_20
    : Route 11 3 20 := by
  intro L g h Q hl hu hg h6 hd p
  by_contra hn
  have hb := p.light (by decide) (by decide)
  by_cases h0 : g=0
  ·
    exact hn ⟨20,⟨by decide,Or.inl (by decide)⟩,grade_a11_3_20_g0 L g (by omega) (by omega) (by omega) (by omega)⟩
  by_cases h1 : g=1
  ·
    exact hn ⟨20,⟨by decide,Or.inl (by decide)⟩,grade_a11_3_20_g1 L g (by omega) (by omega) (by omega) (by omega)⟩
  exact hn (gradesMid3_20 L g h Q hl (by omega) (by omega) hb hd p)
theorem buy11_3_21
    : Route 11 3 21 := by
  intro L g h Q hl hu hg h6 hd p
  by_contra hn
  have hb := p.full (by decide) (by decide)
  have xgrade_a11_3_29575018000000000000000021 : ¬(1848438+10*h ≤ Q 10) := by
    intro hx
    apply hn
    refine grade_a11_3_29575018000000000000000021.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
    · change 0+0*h ≤ Q 8; omega
    · change 0+0*h ≤ Q 9; omega
    · change 1848438+10*h ≤ Q 10; omega
    · change 0+0*h ≤ Q 11; omega
  omega
theorem buy11_3_23
    : Route 11 3 23 := by
  intro L g h Q hl hu hg h6 hd p
  by_contra hn
  have hb := p.light (by decide) (by decide)
  exact hn ⟨23,⟨by decide,Or.inl (by decide)⟩,grade_a11_3_23 L g (by omega) (by omega) (by omega) (by omega)⟩
theorem buy11_3_15
    : Route 11 3 15 := by
  intro L g h Q hl hu hg h6 hd p
  by_contra hn
  have hb := p.dark (by decide) (by decide)
  by_cases h4 : g=4
  ·
    by_cases hL : L<1680000
    ·
      have xgrade_a11_3_278550010000000015 : ¬(1740937+9*h ≤ Q 9) := by
        intro hx
        apply hn
        refine grade_a11_3_278550010000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1740937+9*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a11_3_266301050000000015 : ¬(1664381+9*h ≤ Q 9) := by
        intro hx
        apply hn
        refine grade_a11_3_266301050000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1664381+9*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a11_3_29310890000000000000000015 : ¬(1831930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a11_3_29310890000000000000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 0+0*h ≤ Q 9; omega
        · change 1831930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have heleven := p.eleven (by decide) (by omega)
      have htwenty := p.twenty (by decide) (by omega)
      omega
    have xgrade_a11_3_278550010000000015 : ¬(1740937+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine grade_a11_3_278550010000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1740937+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xgrade_a11_3_27908474000000000000000015Mid : ¬(1744279+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine grade_a11_3_27908474000000000000000015Mid.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1744279+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have htall := p.tall (by decide) (by omega)
    have hdiff := p.diff
    omega
  by_cases h5 : g=5
  ·
    have xgrade_a11_3_278550010000000015 : ¬(1740937+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine grade_a11_3_278550010000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1740937+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xgrade_a11_3_27908474000000000000000015 : ¬(1744279+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine grade_a11_3_27908474000000000000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1744279+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have htall := p.tall (by decide) (by omega)
    have hdiff := p.diff
    omega
  exact hn ⟨15,⟨by decide,Or.inl (by decide)⟩,grade_a11_3_15 L g (by omega) (by omega) (by omega) (by omega)⟩
theorem buy11_3_25
    : Route 11 3 25 := by
  intro L g h Q hl hu hg h6 hd p
  by_contra hn
  have hb := p.dark (by decide) (by decide)
  by_cases h4 : g=4
  ·
    by_cases hL : L<1680000
    ·
      have xgrade_a11_3_278550010000000025 : ¬(1740937+9*h ≤ Q 9) := by
        intro hx
        apply hn
        refine grade_a11_3_278550010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1740937+9*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a11_3_270550010000000025 : ¬(1690937+9*h ≤ Q 9) := by
        intro hx
        apply hn
        refine grade_a11_3_270550010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1690937+9*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a11_3_28334890263830010000000025 : ¬(1648937+9*h ≤ Q 9 ∧ 1770930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a11_3_28334890263830010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1648937+9*h ≤ Q 9; omega
        · change 1770930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a11_3_29310890000000000000000025 : ¬(1831930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a11_3_29310890000000000000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 0+0*h ≤ Q 9; omega
        · change 1831930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have heleven := p.eleven (by decide) (by omega)
      have htwenty := p.twenty (by decide) (by omega)
      omega
    have xgrade_a11_3_278550010000000025 : ¬(1740937+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine grade_a11_3_278550010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1740937+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xgrade_a11_3_27908474000000000000000025Mid : ¬(1744279+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine grade_a11_3_27908474000000000000000025Mid.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1744279+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have htall := p.tall (by decide) (by omega)
    have hdiff := p.diff
    omega
  by_cases h5 : g=5
  ·
    have xgrade_a11_3_278550010000000025 : ¬(1740937+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine grade_a11_3_278550010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1740937+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xgrade_a11_3_27908474000000000000000025 : ¬(1744279+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine grade_a11_3_27908474000000000000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1744279+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have htall := p.tall (by decide) (by omega)
    have hdiff := p.diff
    omega
  exact hn ⟨25,⟨by decide,Or.inl (by decide)⟩,grade_a11_3_25 L g (by omega) (by omega) (by omega) (by omega)⟩
theorem buy12_2_15
    : Route 12 2 15 := by
  intro L g h Q hl hu hg h6 hd p
  by_contra hn
  have h2 := p.cap rfl rfl
  by_cases lj : L<1805000
  ·
    have xgrade_a12_2_267510010000000015 : ¬(1671937+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine grade_a12_2_267510010000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1671937+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xgrade_a12_2_28526890265750010000000015 : ¬(1660937+9*h ≤ Q 9 ∧ 1782930+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine grade_a12_2_28526890265750010000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1660937+9*h ≤ Q 9; omega
      · change 1782930+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xgrade_a12_2_28878890262550010000000015 : ¬(1640937+9*h ≤ Q 9 ∧ 1804930+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine grade_a12_2_28878890262550010000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1640937+9*h ≤ Q 9; omega
      · change 1804930+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xgrade_a12_2_28987690261910010000000015 : ¬(1636937+9*h ≤ Q 9 ∧ 1811730+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine grade_a12_2_28987690261910010000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1636937+9*h ≤ Q 9; omega
      · change 1811730+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xgrade_a12_2_29054890260950010000000015 : ¬(1630937+9*h ≤ Q 9 ∧ 1815930+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine grade_a12_2_29054890260950010000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1630937+9*h ≤ Q 9; omega
      · change 1815930+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xgrade_a12_2_29094890260295610000000015 : ¬(1626847+9*h ≤ Q 9 ∧ 1818430+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine grade_a12_2_29094890260295610000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1626847+9*h ≤ Q 9; omega
      · change 1818430+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xgrade_a12_2_29374890000000000000000015 : ¬(1835930+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine grade_a12_2_29374890000000000000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1835930+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hstair := p.stair (by decide) (by omega)
    omega
  exact hn ⟨15,⟨by decide,Or.inl (by decide)⟩,grade_a12_2_15 L g (by omega) (by omega) (by omega) (by omega)⟩
theorem buy12_2_20
    : Route 12 2 20 := by
  intro L g h Q hl hu hg h6 hd p
  by_contra hn
  by_cases h2 : g≤2
  ·
    by_cases lj : L<1805000
    ·
      have xgrade_a12_2_28526890265750010000000020 : ¬(1660937+9*h ≤ Q 9 ∧ 1782930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_2_28526890265750010000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1660937+9*h ≤ Q 9; omega
        · change 1782930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_2_28535040267510010000000020 : ¬(1671937+9*h ≤ Q 9 ∧ 1783440+0*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_2_28535040267510010000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1671937+9*h ≤ Q 9; omega
        · change 1783440+0*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_2_28878890262550010000000020 : ¬(1640937+9*h ≤ Q 9 ∧ 1804930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_2_28878890262550010000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1640937+9*h ≤ Q 9; omega
        · change 1804930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_2_28987690261910010000000020 : ¬(1636937+9*h ≤ Q 9 ∧ 1811730+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_2_28987690261910010000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1636937+9*h ≤ Q 9; omega
        · change 1811730+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_2_29054890260950010000000020 : ¬(1630937+9*h ≤ Q 9 ∧ 1815930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_2_29054890260950010000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1630937+9*h ≤ Q 9; omega
        · change 1815930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_2_29094890260295610000000020 : ¬(1626847+9*h ≤ Q 9 ∧ 1818430+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_2_29094890260295610000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1626847+9*h ≤ Q 9; omega
        · change 1818430+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_2_29374890000000000000000020 : ¬(1835930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_2_29374890000000000000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 0+0*h ≤ Q 9; omega
        · change 1835930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_2_28238890270550010000000020 : ¬(1690937+9*h ≤ Q 9 ∧ 1764930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_2_28238890270550010000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1690937+9*h ≤ Q 9; omega
        · change 1764930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_2_28334890267510010000000020 : ¬(1671937+9*h ≤ Q 9 ∧ 1770930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_2_28334890267510010000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1671937+9*h ≤ Q 9; omega
        · change 1770930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_2_3219737128003067275350010000000020 : ¬(1720937+9*h ≤ Q 9 ∧ 1750191+11*h ≤ Q 10 ∧ 2012335+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a12_2_3219737128003067275350010000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1720937+9*h ≤ Q 9; omega
        · change 1750191+11*h ≤ Q 10; omega
        · change 2012335+11*h ≤ Q 11; omega
      have xgrade_a12_2_3223877928044475270550010000000020 : ¬(1690937+9*h ≤ Q 9 ∧ 1752779+11*h ≤ Q 10 ∧ 2014923+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a12_2_3223877928044475270550010000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1690937+9*h ≤ Q 9; omega
        · change 1752779+11*h ≤ Q 10; omega
        · change 2014923+11*h ≤ Q 11; omega
      have hstair := p.stair (by decide) (by omega)
      have htwenty := p.twenty (by decide) (by omega)
      have hdiff := p.diff
      omega
    exact hn ⟨20,⟨by decide,Or.inl (by decide)⟩,grade_a12_2_20 L g (by omega) (by omega) (by omega) (by omega)⟩
  by_cases h3 : g=3
  ·
    by_cases lj : L<1840000
    ·
      have xgrade_a12_2_28238890275350010000000020 : ¬(1720937+9*h ≤ Q 9 ∧ 1764930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_2_28238890275350010000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1720937+9*h ≤ Q 9; omega
        · change 1764930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_2_28294890272628090000000020 : ¬(1703925+9*h ≤ Q 9 ∧ 1768430+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_2_28294890272628090000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1703925+9*h ≤ Q 9; omega
        · change 1768430+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_2_29359946000000000000000020 : ¬(1834996+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_2_29359946000000000000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 0+0*h ≤ Q 9; omega
        · change 1834996+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_2_3219737128003067275350010000000020Mid : ¬(1720937+9*h ≤ Q 9 ∧ 1750191+11*h ≤ Q 10 ∧ 2012335+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a12_2_3219737128003067275350010000000020Mid.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1720937+9*h ≤ Q 9; omega
        · change 1750191+11*h ≤ Q 10; omega
        · change 2012335+11*h ≤ Q 11; omega
      have xgrade_a12_2_3223877928044475272628090000000020 : ¬(1703925+9*h ≤ Q 9 ∧ 1752779+11*h ≤ Q 10 ∧ 2014923+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a12_2_3223877928044475272628090000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1703925+9*h ≤ Q 9; omega
        · change 1752779+11*h ≤ Q 10; omega
        · change 2014923+11*h ≤ Q 11; omega
      have htriple := p.triple rfl (by omega)
      have htwenty := p.twenty (by decide) (by omega)
      have hdiff := p.diff
      omega
    exact hn ⟨20,⟨by decide,Or.inl (by decide)⟩,grade_a12_2_20Mid L g (by omega) (by omega) (by omega) (by omega)⟩
  by_cases h4 : g=4
  ·
    by_cases lj : L<1840000
    ·
      have xgrade_a12_2_28238890275350010000000020 : ¬(1720937+9*h ≤ Q 9 ∧ 1764930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_2_28238890275350010000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1720937+9*h ≤ Q 9; omega
        · change 1764930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_2_28294890272628090000000020 : ¬(1703925+9*h ≤ Q 9 ∧ 1768430+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_2_28294890272628090000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1703925+9*h ≤ Q 9; omega
        · change 1768430+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_2_3219737128003067275350010000000020Mid : ¬(1720937+9*h ≤ Q 9 ∧ 1750191+11*h ≤ Q 10 ∧ 2012335+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a12_2_3219737128003067275350010000000020Mid.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1720937+9*h ≤ Q 9; omega
        · change 1750191+11*h ≤ Q 10; omega
        · change 2012335+11*h ≤ Q 11; omega
      have xgrade_a12_2_3223877928044475272628090000000020 : ¬(1703925+9*h ≤ Q 9 ∧ 1752779+11*h ≤ Q 10 ∧ 2014923+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a12_2_3223877928044475272628090000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1703925+9*h ≤ Q 9; omega
        · change 1752779+11*h ≤ Q 10; omega
        · change 2014923+11*h ≤ Q 11; omega
      have hpeak := p.peak rfl (by omega)
      have htwenty := p.twenty (by decide) (by omega)
      have hdiff := p.diff
      omega
    exact hn ⟨20,⟨by decide,Or.inl (by decide)⟩,grade_a12_2_20Mid L g (by omega) (by omega) (by omega) (by omega)⟩
  exact hn ⟨20,⟨by decide,Or.inl (by decide)⟩,grade_a12_2_20High L g (by omega) (by omega) (by omega) (by omega)⟩
theorem buy12_2_25
    : Route 12 2 25 := by
  intro L g h Q hl hu hg h6 hd p
  by_contra hn
  by_cases h2 : g≤2
  ·
    by_cases lj : L<1805000
    ·
      have xgrade_a12_2_28526890265750010000000025 : ¬(1660937+9*h ≤ Q 9 ∧ 1782930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_2_28526890265750010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1660937+9*h ≤ Q 9; omega
        · change 1782930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_2_28535040267510010000000025 : ¬(1671937+9*h ≤ Q 9 ∧ 1783440+0*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_2_28535040267510010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1671937+9*h ≤ Q 9; omega
        · change 1783440+0*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_2_28878890262550010000000025 : ¬(1640937+9*h ≤ Q 9 ∧ 1804930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_2_28878890262550010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1640937+9*h ≤ Q 9; omega
        · change 1804930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_2_28987690261910010000000025 : ¬(1636937+9*h ≤ Q 9 ∧ 1811730+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_2_28987690261910010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1636937+9*h ≤ Q 9; omega
        · change 1811730+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_2_29054890260950010000000025 : ¬(1630937+9*h ≤ Q 9 ∧ 1815930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_2_29054890260950010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1630937+9*h ≤ Q 9; omega
        · change 1815930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_2_29094890260295610000000025 : ¬(1626847+9*h ≤ Q 9 ∧ 1818430+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_2_29094890260295610000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1626847+9*h ≤ Q 9; omega
        · change 1818430+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_2_29374890000000000000000025 : ¬(1835930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_2_29374890000000000000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 0+0*h ≤ Q 9; omega
        · change 1835930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_2_28238890270550010000000025 : ¬(1690937+9*h ≤ Q 9 ∧ 1764930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_2_28238890270550010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1690937+9*h ≤ Q 9; omega
        · change 1764930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_2_28334890267510010000000025 : ¬(1671937+9*h ≤ Q 9 ∧ 1770930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_2_28334890267510010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1671937+9*h ≤ Q 9; omega
        · change 1770930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_2_3219737128003067275350010000000025 : ¬(1720937+9*h ≤ Q 9 ∧ 1750191+11*h ≤ Q 10 ∧ 2012335+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a12_2_3219737128003067275350010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1720937+9*h ≤ Q 9; omega
        · change 1750191+11*h ≤ Q 10; omega
        · change 2012335+11*h ≤ Q 11; omega
      have xgrade_a12_2_3223877928044475270550010000000025 : ¬(1690937+9*h ≤ Q 9 ∧ 1752779+11*h ≤ Q 10 ∧ 2014923+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a12_2_3223877928044475270550010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1690937+9*h ≤ Q 9; omega
        · change 1752779+11*h ≤ Q 10; omega
        · change 2014923+11*h ≤ Q 11; omega
      have hstair := p.stair (by decide) (by omega)
      have htwenty := p.twenty (by decide) (by omega)
      have hdiff := p.diff
      omega
    exact hn ⟨25,⟨by decide,Or.inl (by decide)⟩,grade_a12_2_25 L g (by omega) (by omega) (by omega) (by omega)⟩
  by_cases h3 : g=3
  ·
    by_cases lj : L<1840000
    ·
      have xgrade_a12_2_28238890275350010000000025 : ¬(1720937+9*h ≤ Q 9 ∧ 1764930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_2_28238890275350010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1720937+9*h ≤ Q 9; omega
        · change 1764930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_2_28294890272628090000000025 : ¬(1703925+9*h ≤ Q 9 ∧ 1768430+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_2_28294890272628090000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1703925+9*h ≤ Q 9; omega
        · change 1768430+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_2_29359946000000000000000025 : ¬(1834996+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_2_29359946000000000000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 0+0*h ≤ Q 9; omega
        · change 1834996+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_2_3219737128003067275350010000000025Mid : ¬(1720937+9*h ≤ Q 9 ∧ 1750191+11*h ≤ Q 10 ∧ 2012335+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a12_2_3219737128003067275350010000000025Mid.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1720937+9*h ≤ Q 9; omega
        · change 1750191+11*h ≤ Q 10; omega
        · change 2012335+11*h ≤ Q 11; omega
      have xgrade_a12_2_3223877928044475272628090000000025 : ¬(1703925+9*h ≤ Q 9 ∧ 1752779+11*h ≤ Q 10 ∧ 2014923+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a12_2_3223877928044475272628090000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1703925+9*h ≤ Q 9; omega
        · change 1752779+11*h ≤ Q 10; omega
        · change 2014923+11*h ≤ Q 11; omega
      have htriple := p.triple rfl (by omega)
      have htwenty := p.twenty (by decide) (by omega)
      have hdiff := p.diff
      omega
    exact hn ⟨25,⟨by decide,Or.inl (by decide)⟩,grade_a12_2_25Mid L g (by omega) (by omega) (by omega) (by omega)⟩
  by_cases h4 : g=4
  ·
    by_cases lj : L<1840000
    ·
      have xgrade_a12_2_28238890275350010000000025 : ¬(1720937+9*h ≤ Q 9 ∧ 1764930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_2_28238890275350010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1720937+9*h ≤ Q 9; omega
        · change 1764930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_2_28294890272628090000000025 : ¬(1703925+9*h ≤ Q 9 ∧ 1768430+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_2_28294890272628090000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1703925+9*h ≤ Q 9; omega
        · change 1768430+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_2_3219737128003067275350010000000025Mid : ¬(1720937+9*h ≤ Q 9 ∧ 1750191+11*h ≤ Q 10 ∧ 2012335+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a12_2_3219737128003067275350010000000025Mid.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1720937+9*h ≤ Q 9; omega
        · change 1750191+11*h ≤ Q 10; omega
        · change 2012335+11*h ≤ Q 11; omega
      have xgrade_a12_2_3223877928044475272628090000000025 : ¬(1703925+9*h ≤ Q 9 ∧ 1752779+11*h ≤ Q 10 ∧ 2014923+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a12_2_3223877928044475272628090000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1703925+9*h ≤ Q 9; omega
        · change 1752779+11*h ≤ Q 10; omega
        · change 2014923+11*h ≤ Q 11; omega
      have hpeak := p.peak rfl (by omega)
      have htwenty := p.twenty (by decide) (by omega)
      have hdiff := p.diff
      omega
    exact hn ⟨25,⟨by decide,Or.inl (by decide)⟩,grade_a12_2_25Mid L g (by omega) (by omega) (by omega) (by omega)⟩
  exact hn ⟨25,⟨by decide,Or.inl (by decide)⟩,grade_a12_2_25High L g (by omega) (by omega) (by omega) (by omega)⟩
theorem buy12_3_15
    : Route 12 3 15 := by
  intro L g h Q hl hu hg h6 hd p
  by_contra hn
  have h2 := p.cap rfl rfl
  by_cases lj : L<1805000
  ·
    have xgrade_a12_3_267510010000000015 : ¬(1671937+9*h ≤ Q 9) := by
      intro hx
      apply hn
      refine grade_a12_3_267510010000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1671937+9*h ≤ Q 9; omega
      · change 0+0*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xgrade_a12_3_28526890265750010000000015 : ¬(1660937+9*h ≤ Q 9 ∧ 1782930+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine grade_a12_3_28526890265750010000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1660937+9*h ≤ Q 9; omega
      · change 1782930+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xgrade_a12_3_28878890262550010000000015 : ¬(1640937+9*h ≤ Q 9 ∧ 1804930+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine grade_a12_3_28878890262550010000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1640937+9*h ≤ Q 9; omega
      · change 1804930+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xgrade_a12_3_28987690261910010000000015 : ¬(1636937+9*h ≤ Q 9 ∧ 1811730+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine grade_a12_3_28987690261910010000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1636937+9*h ≤ Q 9; omega
      · change 1811730+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xgrade_a12_3_29054890260950010000000015 : ¬(1630937+9*h ≤ Q 9 ∧ 1815930+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine grade_a12_3_29054890260950010000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1630937+9*h ≤ Q 9; omega
      · change 1815930+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xgrade_a12_3_29094890260295610000000015 : ¬(1626847+9*h ≤ Q 9 ∧ 1818430+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine grade_a12_3_29094890260295610000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 1626847+9*h ≤ Q 9; omega
      · change 1818430+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have xgrade_a12_3_29374890000000000000000015 : ¬(1835930+10*h ≤ Q 10) := by
      intro hx
      apply hn
      refine grade_a12_3_29374890000000000000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
      · change 0+0*h ≤ Q 8; omega
      · change 0+0*h ≤ Q 9; omega
      · change 1835930+10*h ≤ Q 10; omega
      · change 0+0*h ≤ Q 11; omega
    have hstair := p.stair (by decide) (by omega)
    omega
  exact hn ⟨15,⟨by decide,Or.inl (by decide)⟩,grade_a12_3_15 L g (by omega) (by omega) (by omega) (by omega)⟩
theorem buy12_3_20
    : Route 12 3 20 := by
  intro L g h Q hl hu hg h6 hd p
  by_contra hn
  by_cases h2 : g≤2
  ·
    by_cases lj : L<1805000
    ·
      have xgrade_a12_3_28526890265750010000000020 : ¬(1660937+9*h ≤ Q 9 ∧ 1782930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_3_28526890265750010000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1660937+9*h ≤ Q 9; omega
        · change 1782930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_3_28535040267510010000000020 : ¬(1671937+9*h ≤ Q 9 ∧ 1783440+0*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_3_28535040267510010000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1671937+9*h ≤ Q 9; omega
        · change 1783440+0*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_3_28878890262550010000000020 : ¬(1640937+9*h ≤ Q 9 ∧ 1804930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_3_28878890262550010000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1640937+9*h ≤ Q 9; omega
        · change 1804930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_3_28987690261910010000000020 : ¬(1636937+9*h ≤ Q 9 ∧ 1811730+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_3_28987690261910010000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1636937+9*h ≤ Q 9; omega
        · change 1811730+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_3_29054890260950010000000020 : ¬(1630937+9*h ≤ Q 9 ∧ 1815930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_3_29054890260950010000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1630937+9*h ≤ Q 9; omega
        · change 1815930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_3_29094890260295610000000020 : ¬(1626847+9*h ≤ Q 9 ∧ 1818430+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_3_29094890260295610000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1626847+9*h ≤ Q 9; omega
        · change 1818430+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_3_29374890000000000000000020 : ¬(1835930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_3_29374890000000000000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 0+0*h ≤ Q 9; omega
        · change 1835930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_3_28238890270550010000000020 : ¬(1690937+9*h ≤ Q 9 ∧ 1764930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_3_28238890270550010000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1690937+9*h ≤ Q 9; omega
        · change 1764930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_3_28334890267510010000000020 : ¬(1671937+9*h ≤ Q 9 ∧ 1770930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_3_28334890267510010000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1671937+9*h ≤ Q 9; omega
        · change 1770930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_3_3219737128003067275350010000000020 : ¬(1720937+9*h ≤ Q 9 ∧ 1750191+11*h ≤ Q 10 ∧ 2012335+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a12_3_3219737128003067275350010000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1720937+9*h ≤ Q 9; omega
        · change 1750191+11*h ≤ Q 10; omega
        · change 2012335+11*h ≤ Q 11; omega
      have xgrade_a12_3_3223877928044475270550010000000020 : ¬(1690937+9*h ≤ Q 9 ∧ 1752779+11*h ≤ Q 10 ∧ 2014923+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a12_3_3223877928044475270550010000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1690937+9*h ≤ Q 9; omega
        · change 1752779+11*h ≤ Q 10; omega
        · change 2014923+11*h ≤ Q 11; omega
      have hstair := p.stair (by decide) (by omega)
      have htwenty := p.twenty (by decide) (by omega)
      have hdiff := p.diff
      omega
    exact hn ⟨20,⟨by decide,Or.inl (by decide)⟩,grade_a12_3_20 L g (by omega) (by omega) (by omega) (by omega)⟩
  by_cases h3 : g=3
  ·
    by_cases lj : L<1840000
    ·
      have xgrade_a12_3_28238890275350010000000020 : ¬(1720937+9*h ≤ Q 9 ∧ 1764930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_3_28238890275350010000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1720937+9*h ≤ Q 9; omega
        · change 1764930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_3_28294890272628090000000020 : ¬(1703925+9*h ≤ Q 9 ∧ 1768430+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_3_28294890272628090000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1703925+9*h ≤ Q 9; omega
        · change 1768430+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_3_29359946000000000000000020 : ¬(1834996+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_3_29359946000000000000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 0+0*h ≤ Q 9; omega
        · change 1834996+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_3_3219737128003067275350010000000020Mid : ¬(1720937+9*h ≤ Q 9 ∧ 1750191+11*h ≤ Q 10 ∧ 2012335+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a12_3_3219737128003067275350010000000020Mid.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1720937+9*h ≤ Q 9; omega
        · change 1750191+11*h ≤ Q 10; omega
        · change 2012335+11*h ≤ Q 11; omega
      have xgrade_a12_3_3223877928044475272628090000000020 : ¬(1703925+9*h ≤ Q 9 ∧ 1752779+11*h ≤ Q 10 ∧ 2014923+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a12_3_3223877928044475272628090000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1703925+9*h ≤ Q 9; omega
        · change 1752779+11*h ≤ Q 10; omega
        · change 2014923+11*h ≤ Q 11; omega
      have htriple := p.triple rfl (by omega)
      have htwenty := p.twenty (by decide) (by omega)
      have hdiff := p.diff
      omega
    exact hn ⟨20,⟨by decide,Or.inl (by decide)⟩,grade_a12_3_20Mid L g (by omega) (by omega) (by omega) (by omega)⟩
  by_cases h4 : g=4
  ·
    by_cases lj : L<1840000
    ·
      have xgrade_a12_3_28238890275350010000000020 : ¬(1720937+9*h ≤ Q 9 ∧ 1764930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_3_28238890275350010000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1720937+9*h ≤ Q 9; omega
        · change 1764930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_3_28294890272628090000000020 : ¬(1703925+9*h ≤ Q 9 ∧ 1768430+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_3_28294890272628090000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1703925+9*h ≤ Q 9; omega
        · change 1768430+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_3_3219737128003067275350010000000020Mid : ¬(1720937+9*h ≤ Q 9 ∧ 1750191+11*h ≤ Q 10 ∧ 2012335+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a12_3_3219737128003067275350010000000020Mid.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1720937+9*h ≤ Q 9; omega
        · change 1750191+11*h ≤ Q 10; omega
        · change 2012335+11*h ≤ Q 11; omega
      have xgrade_a12_3_3223877928044475272628090000000020 : ¬(1703925+9*h ≤ Q 9 ∧ 1752779+11*h ≤ Q 10 ∧ 2014923+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a12_3_3223877928044475272628090000000020.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1703925+9*h ≤ Q 9; omega
        · change 1752779+11*h ≤ Q 10; omega
        · change 2014923+11*h ≤ Q 11; omega
      have hpeak := p.peak rfl (by omega)
      have htwenty := p.twenty (by decide) (by omega)
      have hdiff := p.diff
      omega
    exact hn ⟨20,⟨by decide,Or.inl (by decide)⟩,grade_a12_3_20Mid L g (by omega) (by omega) (by omega) (by omega)⟩
  exact hn ⟨20,⟨by decide,Or.inl (by decide)⟩,grade_a12_3_20High L g (by omega) (by omega) (by omega) (by omega)⟩
theorem buy12_3_25
    : Route 12 3 25 := by
  intro L g h Q hl hu hg h6 hd p
  by_contra hn
  by_cases h2 : g≤2
  ·
    by_cases lj : L<1805000
    ·
      have xgrade_a12_3_28526890265750010000000025 : ¬(1660937+9*h ≤ Q 9 ∧ 1782930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_3_28526890265750010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1660937+9*h ≤ Q 9; omega
        · change 1782930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_3_28535040267510010000000025 : ¬(1671937+9*h ≤ Q 9 ∧ 1783440+0*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_3_28535040267510010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1671937+9*h ≤ Q 9; omega
        · change 1783440+0*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_3_28878890262550010000000025 : ¬(1640937+9*h ≤ Q 9 ∧ 1804930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_3_28878890262550010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1640937+9*h ≤ Q 9; omega
        · change 1804930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_3_28987690261910010000000025 : ¬(1636937+9*h ≤ Q 9 ∧ 1811730+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_3_28987690261910010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1636937+9*h ≤ Q 9; omega
        · change 1811730+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_3_29054890260950010000000025 : ¬(1630937+9*h ≤ Q 9 ∧ 1815930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_3_29054890260950010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1630937+9*h ≤ Q 9; omega
        · change 1815930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_3_29094890260295610000000025 : ¬(1626847+9*h ≤ Q 9 ∧ 1818430+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_3_29094890260295610000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1626847+9*h ≤ Q 9; omega
        · change 1818430+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_3_29374890000000000000000025 : ¬(1835930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_3_29374890000000000000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 0+0*h ≤ Q 9; omega
        · change 1835930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_3_28238890270550010000000025 : ¬(1690937+9*h ≤ Q 9 ∧ 1764930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_3_28238890270550010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1690937+9*h ≤ Q 9; omega
        · change 1764930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_3_28334890267510010000000025 : ¬(1671937+9*h ≤ Q 9 ∧ 1770930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_3_28334890267510010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1671937+9*h ≤ Q 9; omega
        · change 1770930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_3_3219737128003067275350010000000025 : ¬(1720937+9*h ≤ Q 9 ∧ 1750191+11*h ≤ Q 10 ∧ 2012335+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a12_3_3219737128003067275350010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1720937+9*h ≤ Q 9; omega
        · change 1750191+11*h ≤ Q 10; omega
        · change 2012335+11*h ≤ Q 11; omega
      have xgrade_a12_3_3223877928044475270550010000000025 : ¬(1690937+9*h ≤ Q 9 ∧ 1752779+11*h ≤ Q 10 ∧ 2014923+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a12_3_3223877928044475270550010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1690937+9*h ≤ Q 9; omega
        · change 1752779+11*h ≤ Q 10; omega
        · change 2014923+11*h ≤ Q 11; omega
      have hstair := p.stair (by decide) (by omega)
      have htwenty := p.twenty (by decide) (by omega)
      have hdiff := p.diff
      omega
    exact hn ⟨25,⟨by decide,Or.inl (by decide)⟩,grade_a12_3_25 L g (by omega) (by omega) (by omega) (by omega)⟩
  by_cases h3 : g=3
  ·
    by_cases lj : L<1840000
    ·
      have xgrade_a12_3_28238890275350010000000025 : ¬(1720937+9*h ≤ Q 9 ∧ 1764930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_3_28238890275350010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1720937+9*h ≤ Q 9; omega
        · change 1764930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_3_28294890272628090000000025 : ¬(1703925+9*h ≤ Q 9 ∧ 1768430+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_3_28294890272628090000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1703925+9*h ≤ Q 9; omega
        · change 1768430+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_3_29359946000000000000000025 : ¬(1834996+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_3_29359946000000000000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 0+0*h ≤ Q 9; omega
        · change 1834996+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_3_3219737128003067275350010000000025Mid : ¬(1720937+9*h ≤ Q 9 ∧ 1750191+11*h ≤ Q 10 ∧ 2012335+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a12_3_3219737128003067275350010000000025Mid.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1720937+9*h ≤ Q 9; omega
        · change 1750191+11*h ≤ Q 10; omega
        · change 2012335+11*h ≤ Q 11; omega
      have xgrade_a12_3_3223877928044475272628090000000025 : ¬(1703925+9*h ≤ Q 9 ∧ 1752779+11*h ≤ Q 10 ∧ 2014923+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a12_3_3223877928044475272628090000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1703925+9*h ≤ Q 9; omega
        · change 1752779+11*h ≤ Q 10; omega
        · change 2014923+11*h ≤ Q 11; omega
      have htriple := p.triple rfl (by omega)
      have htwenty := p.twenty (by decide) (by omega)
      have hdiff := p.diff
      omega
    exact hn ⟨25,⟨by decide,Or.inl (by decide)⟩,grade_a12_3_25Mid L g (by omega) (by omega) (by omega) (by omega)⟩
  by_cases h4 : g=4
  ·
    by_cases lj : L<1840000
    ·
      have xgrade_a12_3_28238890275350010000000025 : ¬(1720937+9*h ≤ Q 9 ∧ 1764930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_3_28238890275350010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1720937+9*h ≤ Q 9; omega
        · change 1764930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_3_28294890272628090000000025 : ¬(1703925+9*h ≤ Q 9 ∧ 1768430+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a12_3_28294890272628090000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1703925+9*h ≤ Q 9; omega
        · change 1768430+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a12_3_3219737128003067275350010000000025Mid : ¬(1720937+9*h ≤ Q 9 ∧ 1750191+11*h ≤ Q 10 ∧ 2012335+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a12_3_3219737128003067275350010000000025Mid.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1720937+9*h ≤ Q 9; omega
        · change 1750191+11*h ≤ Q 10; omega
        · change 2012335+11*h ≤ Q 11; omega
      have xgrade_a12_3_3223877928044475272628090000000025 : ¬(1703925+9*h ≤ Q 9 ∧ 1752779+11*h ≤ Q 10 ∧ 2014923+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a12_3_3223877928044475272628090000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1703925+9*h ≤ Q 9; omega
        · change 1752779+11*h ≤ Q 10; omega
        · change 2014923+11*h ≤ Q 11; omega
      have hpeak := p.peak rfl (by omega)
      have htwenty := p.twenty (by decide) (by omega)
      have hdiff := p.diff
      omega
    exact hn ⟨25,⟨by decide,Or.inl (by decide)⟩,grade_a12_3_25Mid L g (by omega) (by omega) (by omega) (by omega)⟩
  exact hn ⟨25,⟨by decide,Or.inl (by decide)⟩,grade_a12_3_25High L g (by omega) (by omega) (by omega) (by omega)⟩
theorem buy13_2_15
    : Route 13 2 15 := by
  intro L g h Q hl hu hg h6 hd p
  by_contra hn
  by_cases h3 : g≤3
  ·
    by_cases lj : L<1805000
    ·
      have xgrade_a13_2_286550010000000015 : ¬(1790937+9*h ≤ Q 9) := by
        intro hx
        apply hn
        refine grade_a13_2_286550010000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1790937+9*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a13_2_28718890000000000000000015 : ¬(1794930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a13_2_28718890000000000000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 0+0*h ≤ Q 9; omega
        · change 1794930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a13_2_3182277900000000284150010000000015 : ¬(1775937+9*h ≤ Q 9 ∧ 1988923+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a13_2_3182277900000000284150010000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1775937+9*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 1988923+11*h ≤ Q 11; omega
      have xgrade_a13_2_3191877900000000281750010000000015 : ¬(1760937+9*h ≤ Q 9 ∧ 1994923+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a13_2_3191877900000000281750010000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1760937+9*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 1994923+11*h ≤ Q 11; omega
      have xgrade_a13_2_3203077900000000280150010000000015 : ¬(1750937+9*h ≤ Q 9 ∧ 2001923+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a13_2_3203077900000000280150010000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1750937+9*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 2001923+11*h ≤ Q 11; omega
      have xgrade_a13_2_3210277900000000278070010000000015 : ¬(1737937+9*h ≤ Q 9 ∧ 2006423+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a13_2_3210277900000000278070010000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1737937+9*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 2006423+11*h ≤ Q 11; omega
      have xgrade_a13_2_3217477900000000275830010000000015 : ¬(1723937+9*h ≤ Q 9 ∧ 2010923+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a13_2_3217477900000000275830010000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1723937+9*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 2010923+11*h ≤ Q 11; omega
      have xgrade_a13_2_3223877900000000000000000000000015 : ¬(2014923+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a13_2_3223877900000000000000000000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 0+0*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 2014923+11*h ≤ Q 11; omega
      have htall := p.tall (by decide) (by omega)
      omega
    exact hn ⟨15,⟨by decide,Or.inl (by decide)⟩,grade_a13_2_15 L g (by omega) (by omega) (by omega) (by omega)⟩
  exact hn ⟨15,⟨by decide,Or.inl (by decide)⟩,grade_a13_2_15High L g (by omega) (by omega) (by omega) (by omega)⟩
theorem buy13_2_25
    : Route 13 2 25 := by
  intro L g h Q hl hu hg h6 hd p
  by_contra hn
  by_cases h3 : g≤3
  ·
    by_cases lj : L<1805000
    ·
      have xgrade_a13_2_286550010000000025 : ¬(1790937+9*h ≤ Q 9) := by
        intro hx
        apply hn
        refine grade_a13_2_286550010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1790937+9*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a13_2_28718890000000000000000025 : ¬(1794930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a13_2_28718890000000000000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 0+0*h ≤ Q 9; omega
        · change 1794930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a13_2_3182277900000000284150010000000025 : ¬(1775937+9*h ≤ Q 9 ∧ 1988923+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a13_2_3182277900000000284150010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1775937+9*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 1988923+11*h ≤ Q 11; omega
      have xgrade_a13_2_3191877900000000281750010000000025 : ¬(1760937+9*h ≤ Q 9 ∧ 1994923+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a13_2_3191877900000000281750010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1760937+9*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 1994923+11*h ≤ Q 11; omega
      have xgrade_a13_2_3203077900000000280150010000000025 : ¬(1750937+9*h ≤ Q 9 ∧ 2001923+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a13_2_3203077900000000280150010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1750937+9*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 2001923+11*h ≤ Q 11; omega
      have xgrade_a13_2_3210277900000000278070010000000025 : ¬(1737937+9*h ≤ Q 9 ∧ 2006423+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a13_2_3210277900000000278070010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1737937+9*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 2006423+11*h ≤ Q 11; omega
      have xgrade_a13_2_3217477900000000275830010000000025 : ¬(1723937+9*h ≤ Q 9 ∧ 2010923+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a13_2_3217477900000000275830010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1723937+9*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 2010923+11*h ≤ Q 11; omega
      have xgrade_a13_2_3223877900000000000000000000000025 : ¬(2014923+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a13_2_3223877900000000000000000000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 0+0*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 2014923+11*h ≤ Q 11; omega
      have htall := p.tall (by decide) (by omega)
      omega
    exact hn ⟨25,⟨by decide,Or.inl (by decide)⟩,grade_a13_2_25 L g (by omega) (by omega) (by omega) (by omega)⟩
  exact hn ⟨25,⟨by decide,Or.inl (by decide)⟩,grade_a13_2_25High L g (by omega) (by omega) (by omega) (by omega)⟩
theorem buy13_3_15
    : Route 13 3 15 := by
  intro L g h Q hl hu hg h6 hd p
  by_contra hn
  by_cases h3 : g≤3
  ·
    by_cases lj : L<1805000
    ·
      have xgrade_a13_3_286550010000000015 : ¬(1790937+9*h ≤ Q 9) := by
        intro hx
        apply hn
        refine grade_a13_3_286550010000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1790937+9*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a13_3_28718890000000000000000015 : ¬(1794930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a13_3_28718890000000000000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 0+0*h ≤ Q 9; omega
        · change 1794930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a13_3_3182277900000000284150010000000015 : ¬(1775937+9*h ≤ Q 9 ∧ 1988923+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a13_3_3182277900000000284150010000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1775937+9*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 1988923+11*h ≤ Q 11; omega
      have xgrade_a13_3_3191877900000000281750010000000015 : ¬(1760937+9*h ≤ Q 9 ∧ 1994923+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a13_3_3191877900000000281750010000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1760937+9*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 1994923+11*h ≤ Q 11; omega
      have xgrade_a13_3_3203077900000000280150010000000015 : ¬(1750937+9*h ≤ Q 9 ∧ 2001923+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a13_3_3203077900000000280150010000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1750937+9*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 2001923+11*h ≤ Q 11; omega
      have xgrade_a13_3_3210277900000000278070010000000015 : ¬(1737937+9*h ≤ Q 9 ∧ 2006423+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a13_3_3210277900000000278070010000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1737937+9*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 2006423+11*h ≤ Q 11; omega
      have xgrade_a13_3_3217477900000000275830010000000015 : ¬(1723937+9*h ≤ Q 9 ∧ 2010923+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a13_3_3217477900000000275830010000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1723937+9*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 2010923+11*h ≤ Q 11; omega
      have xgrade_a13_3_3223877900000000000000000000000015 : ¬(2014923+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a13_3_3223877900000000000000000000000015.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 0+0*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 2014923+11*h ≤ Q 11; omega
      have htall := p.tall (by decide) (by omega)
      omega
    exact hn ⟨15,⟨by decide,Or.inl (by decide)⟩,grade_a13_3_15 L g (by omega) (by omega) (by omega) (by omega)⟩
  exact hn ⟨15,⟨by decide,Or.inl (by decide)⟩,grade_a13_3_15High L g (by omega) (by omega) (by omega) (by omega)⟩
theorem buy13_3_25
    : Route 13 3 25 := by
  intro L g h Q hl hu hg h6 hd p
  by_contra hn
  by_cases h3 : g≤3
  ·
    by_cases lj : L<1805000
    ·
      have xgrade_a13_3_286550010000000025 : ¬(1790937+9*h ≤ Q 9) := by
        intro hx
        apply hn
        refine grade_a13_3_286550010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1790937+9*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a13_3_28718890000000000000000025 : ¬(1794930+10*h ≤ Q 10) := by
        intro hx
        apply hn
        refine grade_a13_3_28718890000000000000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 0+0*h ≤ Q 9; omega
        · change 1794930+10*h ≤ Q 10; omega
        · change 0+0*h ≤ Q 11; omega
      have xgrade_a13_3_3182277900000000284150010000000025 : ¬(1775937+9*h ≤ Q 9 ∧ 1988923+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a13_3_3182277900000000284150010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1775937+9*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 1988923+11*h ≤ Q 11; omega
      have xgrade_a13_3_3191877900000000281750010000000025 : ¬(1760937+9*h ≤ Q 9 ∧ 1994923+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a13_3_3191877900000000281750010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1760937+9*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 1994923+11*h ≤ Q 11; omega
      have xgrade_a13_3_3203077900000000280150010000000025 : ¬(1750937+9*h ≤ Q 9 ∧ 2001923+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a13_3_3203077900000000280150010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1750937+9*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 2001923+11*h ≤ Q 11; omega
      have xgrade_a13_3_3210277900000000278070010000000025 : ¬(1737937+9*h ≤ Q 9 ∧ 2006423+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a13_3_3210277900000000278070010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1737937+9*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 2006423+11*h ≤ Q 11; omega
      have xgrade_a13_3_3217477900000000275830010000000025 : ¬(1723937+9*h ≤ Q 9 ∧ 2010923+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a13_3_3217477900000000275830010000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 1723937+9*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 2010923+11*h ≤ Q 11; omega
      have xgrade_a13_3_3223877900000000000000000000000025 : ¬(2014923+11*h ≤ Q 11) := by
        intro hx
        apply hn
        refine grade_a13_3_3223877900000000000000000000000025.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
        · change 0+0*h ≤ Q 8; omega
        · change 0+0*h ≤ Q 9; omega
        · change 0+0*h ≤ Q 10; omega
        · change 2014923+11*h ≤ Q 11; omega
      have htall := p.tall (by decide) (by omega)
      omega
    exact hn ⟨25,⟨by decide,Or.inl (by decide)⟩,grade_a13_3_25 L g (by omega) (by omega) (by omega) (by omega)⟩
  exact hn ⟨25,⟨by decide,Or.inl (by decide)⟩,grade_a13_3_25High L g (by omega) (by omega) (by omega) (by omega)⟩
theorem buy14_2_15
    : Route 14 2 15 := by
  exact grade_a14_2_15.route (by decide)
theorem buy14_2_25
    : Route 14 2 25 := by
  intro L g h Q hl hu hg h6 hd p
  by_contra hn
  have cvgrade_a14_2_25_q11 : GradeRegion 14 6 2 3355422000000000000000000000000025 1834994 3566881 0 6 := by
    intro j m h1 h2 h3 h4
    exact grade_a14_2_25_q11 j m (by omega) (by omega) (by simp [gradeFloor,firstSlope]) h4
  have cvgrade_a14_2_25_q9 : GradeRegion 14 6 2 314570850000000025 1834994 3566881 0 6 := by
    intro j m h1 h2 h3 h4
    exact grade_a14_2_25_q9 j m (by omega) (by omega) (by simp [gradeFloor,firstSlope]) h4
  by_cases h3 : g≤3
  ·
    exact hn ⟨25,⟨by decide,Or.inl (by decide)⟩,grade_a14_2_25_low L g (by omega) (by omega) (by omega) (by omega)⟩
  have xcvgrade_a14_2_25_q11 : ¬(2097138+12*h ≤ Q 11) := by
    intro hx
    apply hn
    refine cvgrade_a14_2_25_q11.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
    · change 0+0*h ≤ Q 8; omega
    · change 0+0*h ≤ Q 9; omega
    · change 0+0*h ≤ Q 10; omega
    · change 2097138+12*h ≤ Q 11; omega
  have xcvgrade_a14_2_25_q9 : ¬(1966067+13*h ≤ Q 9) := by
    intro hx
    apply hn
    refine cvgrade_a14_2_25_q9.buy (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
    · change 0+0*h ≤ Q 8; omega
    · change 1966067+13*h ≤ Q 9; omega
    · change 0+0*h ≤ Q 10; omega
    · change 0+0*h ≤ Q 11; omega
  have hcrest := p.crest rfl (by omega)
  omega
theorem buy14_3_15
    : Route 14 3 15 := by
  exact grade_a14_3_15.route (by decide)
theorem buy14_3_25
    : Route 14 3 25 := by
  exact grade_a14_3_25.route (by decide)
theorem buy15_2_15
    : Route 15 2 15 := by
  exact grade_a15_2_15.route (by decide)
theorem buy15_2_25
    : Route 15 2 25 := by
  exact grade_a15_2_25.route (by decide)
theorem buy15_3_15
    : Route 15 3 15 := by
  exact grade_a15_3_15.route (by decide)
theorem buy15_3_25
    : Route 15 3 25 := by
  exact grade_a15_3_25.route (by decide)
theorem plans  : All := by
  refine ⟨grade_a12_2_14,grade_a12_2_16,?_,?_,?_⟩
  · intro L g hl hu hg h6
    exact grade_a12_3_14 L g hl (by omega) (by simpa [gradeFloor,firstSlope] using hg) h6
  · intro L g hl hu hg h6
    exact grade_a12_3_16 L g hl (by omega) (by simpa [gradeFloor,firstSlope] using hg) h6
  intro b r χ hl hu hr hc
  interval_cases b
  · norm_num [Uses, LegacyUses] at hc
    rcases hr with rfl|rfl <;> rcases hc with rfl|rfl
    · exact buy8_2_15
    · exact buy8_2_25
    · exact buy8_3_15
    · exact buy8_3_25
  · norm_num [Uses, LegacyUses] at hc
    rcases hr with rfl|rfl <;> rcases hc with rfl|rfl
    · exact buy9_2_15
    · exact buy9_2_25
    · exact buy9_3_15
    · exact buy9_3_25
  · norm_num [Uses, LegacyUses] at hc
    rcases hr with rfl|rfl <;> rcases hc with rfl|rfl|rfl|rfl|rfl
    · exact buy10_2_15
    · exact buy10_2_26
    · exact buy10_2_27
    · exact buy10_2_28
    · exact buy10_2_29
    · exact buy10_3_15
    · exact buy10_3_26
    · exact buy10_3_27
    · exact buy10_3_28
    · exact buy10_3_29
  · norm_num [Uses, LegacyUses] at hc
    rcases hr with rfl|rfl <;> rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact buy11_2_10
    · exact buy11_2_11
    · exact buy11_2_13
    · exact buy11_2_20
    · exact buy11_2_21
    · exact buy11_2_23
    · exact buy11_2_15
    · exact buy11_2_25
    · exact buy11_3_10
    · exact buy11_3_11
    · exact buy11_3_13
    · exact buy11_3_20
    · exact buy11_3_21
    · exact buy11_3_23
    · exact buy11_3_15
    · exact buy11_3_25
  · norm_num [Uses, LegacyUses] at hc
    rcases hr with rfl|rfl <;> rcases hc with rfl|rfl|rfl
    · exact buy12_2_15
    · exact buy12_2_20
    · exact buy12_2_25
    · exact buy12_3_15
    · exact buy12_3_20
    · exact buy12_3_25
  · norm_num [Uses, LegacyUses] at hc
    rcases hr with rfl|rfl <;> rcases hc with rfl|rfl
    · exact buy13_2_15
    · exact buy13_2_25
    · exact buy13_3_15
    · exact buy13_3_25
  · norm_num [Uses, LegacyUses] at hc
    rcases hr with rfl|rfl <;> rcases hc with rfl|rfl
    · exact buy14_2_15
    · exact buy14_2_25
    · exact buy14_3_15
    · exact buy14_3_25
  · norm_num [Uses, LegacyUses] at hc
    rcases hr with rfl|rfl <;> rcases hc with rfl|rfl
    · exact buy15_2_15
    · exact buy15_2_25
    · exact buy15_3_15
    · exact buy15_3_25
end Aster71.Swell.Affine

theorem Aster71.through1007 : GoalPacket7101.ExcludeAt 250220000000000000 1 1007 :=
  Affine7111.lower Aster71.Swell.Affine.plans
