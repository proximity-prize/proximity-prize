import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle
set_option maxRecDepth 6500
set_option maxHeartbeats 4000000
def row0 : Row := ⟨(.node (-5518542) (.node 1 .zero .zero) (.node 0 (.node (-2) .zero .zero) .zero)), .le⟩
theorem holds0 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 1) ≤ ((5518542 : ℚ) + ((2 : ℚ) * (x 4))))) : row0.Holds x := by
  norm_num [row0, Row.Holds, Form.eval, one]
  linarith only [h]

def row1 : Row := ⟨(.node 0 (.node 0 .zero (.node 0 (.node (-1) .zero .zero) .zero)) .zero), .le⟩
theorem holds1 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 9) ≥ (0 : ℚ))) : row1.Holds x := by
  norm_num [row1, Row.Holds, Form.eval, one]
  linarith only [h]

def row2 : Row := ⟨(.node 0 .zero (.node 0 .zero (.node 0 (.node (-1) .zero .zero) .zero))), .le⟩
theorem holds2 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 10) ≥ (0 : ℚ))) : row2.Holds x := by
  norm_num [row2, Row.Holds, Form.eval, one]
  linarith only [h]

def row3 : Row := ⟨(.node 0 .zero (.node 0 (.node 0 .zero (.node (-1) .zero .zero)) .zero)), .le⟩
theorem holds3 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 12) ≥ (0 : ℚ))) : row3.Holds x := by
  norm_num [row3, Row.Holds, Form.eval, one]
  linarith only [h]

def row4 : Row := ⟨(.node 0 .zero (.node 0 (.node 0 .zero (.node 0 (.node (-1) .zero .zero) .zero)) .zero)), .le⟩
theorem holds4 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 20) ≥ (0 : ℚ))) : row4.Holds x := by
  norm_num [row4, Row.Holds, Form.eval, one]
  linarith only [h]

def row5 : Row := ⟨(.node 0 (.node 0 .zero (.node 0 .zero (.node 0 (.node (-1) .zero .zero) .zero))) .zero), .le⟩
theorem holds5 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 21) ≥ (0 : ℚ))) : row5.Holds x := by
  norm_num [row5, Row.Holds, Form.eval, one]
  linarith only [h]

def row6 : Row := ⟨(.node 0 (.node 0 .zero (.node 0 (.node (-1) .zero .zero) .zero)) (.node 0 .zero (.node 0 .zero (.node 1 .zero .zero)))), .le⟩
theorem holds6 (x : ℕ → ℚ) (one : x 0=1) (h : (((0 : ℚ) + ((-(1 : ℚ)) * (x 9)) + ((1 : ℚ) * (x 14))) ≤ (0 : ℚ))) : row6.Holds x := by
  norm_num [row6, Row.Holds, Form.eval, one]
  linarith only [h]

def row7 : Row := ⟨(.node 1482269 (.node 0 (.node 0 .zero (.node (-2097152) .zero .zero)) (.node 0 .zero (.node (-2097152) .zero .zero))) (.node 0 (.node 0 .zero (.node (-2097152) .zero .zero)) (.node 0 .zero (.node (-2097152) .zero .zero)))), .le⟩
theorem holds7 (x : ℕ → ℚ) (one : x 0=1) (h : (((0 : ℚ) + ((-(2097152 : ℚ)) * (x 11)) + ((-(2097152 : ℚ)) * (x 12)) + ((-(2097152 : ℚ)) * (x 13)) + ((-(2097152 : ℚ)) * (x 14))) ≤ (-(1482269 : ℚ)))) : row7.Holds x := by
  norm_num [row7, Row.Holds, Form.eval, one]
  linarith only [h]

def row8 : Row := ⟨(.node (-15) (.node 0 (.node 0 (.node 1048576 .zero (.node (-1048576) .zero .zero)) .zero) (.node 0 (.node 3145728 .zero .zero) (.node 0 (.node (-3145728) .zero .zero) .zero))) (.node 0 (.node 0 (.node 3145728 .zero .zero) (.node 0 (.node (-1048576) .zero .zero) .zero)) .zero)), .le⟩
theorem holds8 (x : ℕ → ℚ) (one : x 0=1) (h : (((0 : ℚ) + ((1048576 : ℚ) * (x 7)) + ((3145728 : ℚ) * (x 8)) + ((3145728 : ℚ) * (x 9)) + ((-(1048576 : ℚ)) * (x 20)) + ((-(3145728 : ℚ)) * (x 21)) + ((-(1048576 : ℚ)) * (x 23))) ≤ (15 : ℚ))) : row8.Holds x := by
  norm_num [row8, Row.Holds, Form.eval, one]
  linarith only [h]

def row9 : Row := ⟨(.node (-15) (.node 0 (.node 0 .zero (.node 0 (.node (-1048576) .zero .zero) .zero)) (.node 0 .zero (.node 1048576 (.node (-1048576) .zero .zero) .zero))) (.node 0 (.node 0 .zero (.node 1048576 (.node (-1048576) .zero .zero) .zero)) (.node 0 .zero (.node 0 (.node (-1048576) .zero .zero) .zero)))), .le⟩
theorem holds9 (x : ℕ → ℚ) (one : x 0=1) (h : (((0 : ℚ) + ((1048576 : ℚ) * (x 12)) + ((1048576 : ℚ) * (x 13)) + ((-(1048576 : ℚ)) * (x 19)) + ((-(1048576 : ℚ)) * (x 20)) + ((-(1048576 : ℚ)) * (x 21)) + ((-(1048576 : ℚ)) * (x 22))) ≤ (15 : ℚ))) : row9.Holds x := by
  norm_num [row9, Row.Holds, Form.eval, one]
  linarith only [h]

def row10 : Row := ⟨(.node (-15) (.node 0 (.node 0 (.node 1048576 .zero (.node (-1048576) .zero .zero)) .zero) (.node 0 (.node 3145728 .zero .zero) (.node 0 (.node (-3145728) .zero .zero) .zero))) (.node 0 (.node 0 (.node 3145728 .zero (.node 2097152 .zero .zero)) (.node 0 (.node (-1048576) .zero .zero) .zero)) (.node 0 .zero (.node 0 (.node (-1048576) .zero .zero) .zero)))), .le⟩
theorem holds10 (x : ℕ → ℚ) (one : x 0=1) (h : (((0 : ℚ) + ((1048576 : ℚ) * (x 7)) + ((3145728 : ℚ) * (x 8)) + ((3145728 : ℚ) * (x 9)) + ((-(1048576 : ℚ)) * (x 20)) + ((-(3145728 : ℚ)) * (x 21)) + ((-(1048576 : ℚ)) * (x 22)) + ((-(1048576 : ℚ)) * (x 23)) + ((2097152 : ℚ) * (x 24))) ≤ (15 : ℚ))) : row10.Holds x := by
  norm_num [row10, Row.Holds, Form.eval, one]
  linarith only [h]

def row11 : Row := ⟨(.node (-524303) (.node 0 (.node 0 (.node 0 (.node (-1048576) .zero .zero) .zero) (.node 0 (.node 1048576 .zero .zero) .zero)) .zero) .zero), .le⟩
theorem holds11 (x : ℕ → ℚ) (one : x 0=1) (h : (((0 : ℚ) + ((-(1048576 : ℚ)) * (x 15)) + ((1048576 : ℚ) * (x 19))) ≤ (524303 : ℚ))) : row11.Holds x := by
  norm_num [row11, Row.Holds, Form.eval, one]
  linarith only [h]

def row12 : Row := ⟨(.node 524273 (.node 0 (.node 0 (.node 0 (.node (-4194304) .zero .zero) (.node 1048576 .zero .zero)) .zero) .zero) (.node 0 .zero (.node 0 (.node 0 .zero (.node (-524288) .zero .zero)) .zero))), .le⟩
theorem holds12 (x : ℕ → ℚ) (one : x 0=1) (h : (((0 : ℚ) + ((-(4194304 : ℚ)) * (x 15)) + ((1048576 : ℚ) * (x 23)) + ((-(524288 : ℚ)) * (x 26))) ≤ (-(524273 : ℚ)))) : row12.Holds x := by
  norm_num [row12, Row.Holds, Form.eval, one]
  linarith only [h]

def row13 : Row := ⟨(.node (-15) (.node 0 (.node 0 (.node 1048576 (.node 5242880 .zero .zero) (.node (-1048576) .zero .zero)) .zero) (.node 0 (.node 7340032 .zero .zero) (.node 0 (.node 2097152 .zero .zero) .zero))) (.node 0 (.node 0 (.node 3145728 (.node (-1048576) .zero .zero) .zero) (.node 0 (.node 2097152 .zero .zero) .zero)) (.node 1048576 (.node 4194304 .zero .zero) (.node 0 (.node 2097152 .zero .zero) .zero)))), .le⟩
theorem holds13 (x : ℕ → ℚ) (one : x 0=1) (h : (((0 : ℚ) + ((1048576 : ℚ) * (x 6)) + ((1048576 : ℚ) * (x 7)) + ((3145728 : ℚ) * (x 8)) + ((7340032 : ℚ) * (x 9)) + ((4194304 : ℚ) * (x 10)) + ((5242880 : ℚ) * (x 15)) + ((-(1048576 : ℚ)) * (x 16)) + ((2097152 : ℚ) * (x 20)) + ((2097152 : ℚ) * (x 21)) + ((2097152 : ℚ) * (x 22)) + ((-(1048576 : ℚ)) * (x 23))) ≤ (15 : ℚ))) : row13.Holds x := by
  norm_num [row13, Row.Holds, Form.eval, one]
  linarith only [h]

def row14 : Row := ⟨(.node (-3670031) (.node 0 (.node 0 (.node 4194304 (.node 4194304 .zero .zero) .zero) .zero) (.node 0 .zero (.node 0 (.node 6291456 .zero .zero) .zero))) (.node 0 (.node 0 (.node 0 (.node 1048576 .zero .zero) .zero) (.node 0 (.node 2097152 .zero .zero) .zero)) (.node 6291456 (.node 0 .zero (.node 524288 .zero .zero)) .zero))), .le⟩
theorem holds14 (x : ℕ → ℚ) (one : x 0=1) (h : (((0 : ℚ) + ((6291456 : ℚ) * (x 6)) + ((4194304 : ℚ) * (x 7)) + ((4194304 : ℚ) * (x 15)) + ((1048576 : ℚ) * (x 16)) + ((2097152 : ℚ) * (x 20)) + ((6291456 : ℚ) * (x 21)) + ((524288 : ℚ) * (x 26))) ≤ (3670031 : ℚ))) : row14.Holds x := by
  norm_num [row14, Row.Holds, Form.eval, one]
  linarith only [h]

def row15 : Row := ⟨(.node (-15) (.node 0 (.node 0 (.node 3145728 .zero (.node (-1048576) .zero .zero)) .zero) (.node 0 (.node 3145728 .zero .zero) (.node 0 (.node (-3145728) .zero .zero) .zero))) (.node 0 (.node 0 (.node 3145728 .zero (.node (-2097152) .zero .zero)) (.node 0 (.node (-3145728) .zero .zero) .zero)) (.node 0 .zero (.node 0 (.node (-2097152) .zero .zero) .zero)))), .le⟩
theorem holds15 (x : ℕ → ℚ) (one : x 0=1) (h : (((0 : ℚ) + ((3145728 : ℚ) * (x 7)) + ((3145728 : ℚ) * (x 8)) + ((3145728 : ℚ) * (x 9)) + ((-(3145728 : ℚ)) * (x 20)) + ((-(3145728 : ℚ)) * (x 21)) + ((-(2097152 : ℚ)) * (x 22)) + ((-(1048576 : ℚ)) * (x 23)) + ((-(2097152 : ℚ)) * (x 24))) ≤ (15 : ℚ))) : row15.Holds x := by
  norm_num [row15, Row.Holds, Form.eval, one]
  linarith only [h]

def row16 : Row := ⟨(.node (-15) (.node 0 (.node 0 (.node 1048576 .zero (.node (-1048576) .zero .zero)) .zero) (.node 0 (.node (-1048576) .zero .zero) (.node 0 (.node (-8388608) .zero .zero) .zero))) (.node 0 (.node 0 (.node 3145728 (.node 1048576 .zero .zero) .zero) (.node 0 (.node (-5242880) .zero .zero) .zero)) (.node (-1048576) (.node (-4194304) .zero .zero) (.node 0 (.node (-3145728) .zero .zero) .zero)))), .le⟩
theorem holds16 (x : ℕ → ℚ) (one : x 0=1) (h : (((0 : ℚ) + ((-(1048576 : ℚ)) * (x 6)) + ((1048576 : ℚ) * (x 7)) + ((3145728 : ℚ) * (x 8)) + ((-(1048576 : ℚ)) * (x 9)) + ((-(4194304 : ℚ)) * (x 10)) + ((1048576 : ℚ) * (x 16)) + ((-(5242880 : ℚ)) * (x 20)) + ((-(8388608 : ℚ)) * (x 21)) + ((-(3145728 : ℚ)) * (x 22)) + ((-(1048576 : ℚ)) * (x 23))) ≤ (15 : ℚ))) : row16.Holds x := by
  norm_num [row16, Row.Holds, Form.eval, one]
  linarith only [h]

def row17 : Row := ⟨(.node 1 (.node 0 (.node 0 (.node (-1) .zero .zero) .zero) (.node 0 (.node (-1) .zero .zero) .zero)) (.node 0 (.node 0 (.node (-1) .zero .zero) .zero) (.node (-1) .zero .zero))), .le⟩
theorem holds17 (x : ℕ → ℚ) (one : x 0=1) (h : (((0 : ℚ) + ((-(1 : ℚ)) * (x 6)) + ((-(1 : ℚ)) * (x 7)) + ((-(1 : ℚ)) * (x 8)) + ((-(1 : ℚ)) * (x 9))) ≤ (-(1 : ℚ)))) : row17.Holds x := by
  norm_num [row17, Row.Holds, Form.eval, one]
  linarith only [h]

def row18 : Row := ⟨(.node 0 (.node 0 .zero (.node 0 (.node (-2097152) .zero .zero) .zero)) (.node 0 (.node 1 .zero .zero) .zero)), .eq⟩
theorem holds18 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 4) = ((2097152 : ℚ) * (x 9)))) : row18.Holds x := by
  norm_num [row18, Row.Holds, Form.eval, one]
  linarith only [h]

def row19 : Row := ⟨(.node 0 (.node 1 .zero .zero) (.node 0 .zero (.node 0 (.node 0 .zero (.node (-1048575) .zero .zero)) .zero))), .eq⟩
theorem holds19 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 1) = ((1048575 : ℚ) * (x 26)))) : row19.Holds x := by
  norm_num [row19, Row.Holds, Form.eval, one]
  linarith only [h]

def row20 : Row := ⟨(.node (-1069545) (.node 1 (.node 0 .zero (.node 2097152 .zero .zero)) (.node 0 .zero (.node (-6291456) .zero .zero))) (.node 0 (.node 0 .zero (.node (-2097152) .zero .zero)) (.node 0 .zero (.node (-10485760) .zero .zero)))), .le⟩
theorem holds20 (x : ℕ → ℚ) (one : x 0=1) (h : ((((x 1) + ((2097152 : ℚ) * (x 11))) - ((2097152 : ℚ) * ((x 12) + ((3 : ℚ) * (x 13)) + ((5 : ℚ) * (x 14)))) - (1048574 : ℚ)) ≤ (20971 : ℚ))) : row20.Holds x := by
  norm_num [row20, Row.Holds, Form.eval, one]
  linarith only [h]

def row21 : Row := ⟨(.node (-5540540) (.node 1 .zero .zero) .zero), .le⟩
theorem holds21 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 1) ≤ (5540540 : ℚ))) : row21.Holds x := by
  norm_num [row21, Row.Holds, Form.eval, one]
  linarith only [h]

def row22 : Row := ⟨(.node 0 (.node 0 (.node 0 .zero (.node 1 .zero .zero)) .zero) (.node 0 .zero (.node (-1) .zero .zero))), .le⟩
theorem holds22 (x : ℕ → ℚ) (one : x 0=1) (h : (((0 : ℚ) + ((-(1 : ℚ)) * (x 6)) + ((1 : ℚ) * (x 11))) ≤ (0 : ℚ))) : row22.Holds x := by
  norm_num [row22, Row.Holds, Form.eval, one]
  linarith only [h]

def row23 : Row := ⟨(.node 0 (.node 0 .zero (.node 0 .zero (.node 1 .zero .zero))) (.node 0 (.node 0 (.node (-1) .zero .zero) .zero) .zero)), .le⟩
theorem holds23 (x : ℕ → ℚ) (one : x 0=1) (h : (((0 : ℚ) + ((-(1 : ℚ)) * (x 8)) + ((1 : ℚ) * (x 13))) ≤ (0 : ℚ))) : row23.Holds x := by
  norm_num [row23, Row.Holds, Form.eval, one]
  linarith only [h]

def row24 : Row := ⟨(.node 2621425 .zero (.node 0 (.node 0 (.node 0 (.node 1048576 .zero .zero) .zero) .zero) (.node 0 (.node 0 .zero (.node (-524288) .zero .zero)) .zero))), .le⟩
theorem holds24 (x : ℕ → ℚ) (one : x 0=1) (h : (((0 : ℚ) + ((1048576 : ℚ) * (x 16)) + ((-(524288 : ℚ)) * (x 26))) ≤ (-(2621425 : ℚ)))) : row24.Holds x := by
  norm_num [row24, Row.Holds, Form.eval, one]
  linarith only [h]

def row25 : Row := ⟨(.node (-3145743) (.node 0 (.node 0 (.node 4194304 (.node 5242880 .zero .zero) .zero) .zero) (.node 0 (.node 0 (.node 2097152 .zero .zero) .zero) (.node 0 (.node 6291456 .zero .zero) .zero))) (.node 0 (.node 0 .zero (.node 0 (.node 2097152 .zero .zero) .zero)) (.node 6291456 .zero .zero))), .le⟩
theorem holds25 (x : ℕ → ℚ) (one : x 0=1) (h : (((0 : ℚ) + ((6291456 : ℚ) * (x 6)) + ((4194304 : ℚ) * (x 7)) + ((5242880 : ℚ) * (x 15)) + ((2097152 : ℚ) * (x 17)) + ((2097152 : ℚ) * (x 20)) + ((6291456 : ℚ) * (x 21))) ≤ (3145743 : ℚ))) : row25.Holds x := by
  norm_num [row25, Row.Holds, Form.eval, one]
  linarith only [h]

def row26 : Row := ⟨(.node 0 (.node 0 .zero (.node 0 (.node 3 (.node (-1) .zero .zero) .zero) (.node 0 (.node 1 .zero .zero) .zero))) (.node 0 (.node 0 (.node 1 .zero .zero) (.node 0 (.node 1 .zero .zero) .zero)) (.node 0 (.node 2 .zero .zero) (.node 0 (.node 1 .zero .zero) .zero)))), .le⟩
theorem holds26 (x : ℕ → ℚ) (one : x 0=1) (h : (((0 : ℚ) + ((1 : ℚ) * (x 8)) + ((3 : ℚ) * (x 9)) + ((2 : ℚ) * (x 10)) + ((-(1 : ℚ)) * (x 17)) + ((1 : ℚ) * (x 20)) + ((1 : ℚ) * (x 21)) + ((1 : ℚ) * (x 22))) ≤ (0 : ℚ))) : row26.Holds x := by
  norm_num [row26, Row.Holds, Form.eval, one]
  linarith only [h]

def row27 : Row := ⟨(.node 5242874 (.node (-1) .zero .zero) .zero), .le⟩
theorem holds27 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 1) ≥ (5242874 : ℚ))) : row27.Holds x := by
  norm_num [row27, Row.Holds, Form.eval, one]
  linarith only [h]

def row28 : Row := ⟨(.node 0 .zero (.node 0 (.node (-1) .zero .zero) .zero)), .le⟩
theorem holds28 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 4) ≥ (0 : ℚ))) : row28.Holds x := by
  norm_num [row28, Row.Holds, Form.eval, one]
  linarith only [h]

def row29 : Row := ⟨(.node (-32999) (.node 0 .zero (.node 1 .zero .zero)) (.node 0 (.node 3 .zero .zero) .zero)), .le⟩
theorem holds29 (x : ℕ → ℚ) (one : x 0=1) (h : (((x 5) + ((3 : ℚ) * (x 4))) ≤ (32999 : ℚ))) : row29.Holds x := by
  norm_num [row29, Row.Holds, Form.eval, one]
  linarith only [h]

def row30 : Row := ⟨(.node 0 (.node 0 (.node 0 .zero (.node (-1) .zero .zero)) .zero) .zero), .le⟩
theorem holds30 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 11) ≥ (0 : ℚ))) : row30.Holds x := by
  norm_num [row30, Row.Holds, Form.eval, one]
  linarith only [h]

def row31 : Row := ⟨(.node (-1) (.node 0 (.node 0 (.node 1 .zero .zero) .zero) (.node 0 (.node 1 .zero .zero) .zero)) (.node 0 (.node 0 (.node 1 .zero .zero) .zero) (.node 1 .zero .zero))), .le⟩
theorem holds31 (x : ℕ → ℚ) (one : x 0=1) (h : (((0 : ℚ) + ((1 : ℚ) * (x 6)) + ((1 : ℚ) * (x 7)) + ((1 : ℚ) * (x 8)) + ((1 : ℚ) * (x 9))) ≤ (1 : ℚ))) : row31.Holds x := by
  norm_num [row31, Row.Holds, Form.eval, one]
  linarith only [h]

def row32 : Row := ⟨(.node 0 .zero (.node 1 .zero (.node (-2097152) .zero .zero))), .eq⟩
theorem holds32 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 2) = ((2097152 : ℚ) * (x 6)))) : row32.Holds x := by
  norm_num [row32, Row.Holds, Form.eval, one]
  linarith only [h]

def row33 : Row := ⟨(.node 0 (.node 0 (.node 1 (.node (-2097152) .zero .zero) .zero) .zero) .zero), .eq⟩
theorem holds33 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 3) = ((2097152 : ℚ) * (x 7)))) : row33.Holds x := by
  norm_num [row33, Row.Holds, Form.eval, one]
  linarith only [h]

def row34 : Row := ⟨(.node (-1482999) (.node 0 (.node 0 .zero (.node 2097152 .zero .zero)) (.node 0 .zero (.node 2097152 .zero .zero))) (.node 0 (.node 0 .zero (.node 2097152 .zero .zero)) (.node 0 .zero (.node 2097152 .zero .zero)))), .le⟩
theorem holds34 (x : ℕ → ℚ) (one : x 0=1) (h : (((2097152 : ℚ) * ((x 11) + (x 12) + (x 13) + (x 14))) ≤ (1482999 : ℚ))) : row34.Holds x := by
  norm_num [row34, Row.Holds, Form.eval, one]
  linarith only [h]

def row35 : Row := ⟨(.node 211413319 (.node 0 (.node (-160) .zero .zero) (.node (-160) .zero .zero)) (.node (-160) (.node 1940 .zero .zero) .zero)), .lt⟩
theorem holds35 (x : ℕ → ℚ) (one : x 0=1) (h : (((211413319 : ℚ) + ((-(160 : ℚ)) * (x 2)) + ((-(160 : ℚ)) * (x 3)) + ((1940 : ℚ) * (x 4)) + ((-(160 : ℚ)) * (x 5))) < (0 : ℚ))) : row35.Holds x := by
  norm_num [row35, Row.Holds, Form.eval, one]
  linarith only [h]

def row36 : Row := ⟨(.node 216656194 (.node (-1) (.node (-160) .zero .zero) (.node (-160) .zero .zero)) (.node (-160) (.node 1940 .zero .zero) .zero)), .lt⟩
theorem holds36 (x : ℕ → ℚ) (one : x 0=1) (h : (((216656194 : ℚ) + ((-(1 : ℚ)) * (x 1)) + ((-(160 : ℚ)) * (x 2)) + ((-(160 : ℚ)) * (x 3)) + ((1940 : ℚ) * (x 4)) + ((-(160 : ℚ)) * (x 5))) < (0 : ℚ))) : row36.Holds x := by
  norm_num [row36, Row.Holds, Form.eval, one]
  linarith only [h]

def row37 : Row := ⟨(.node 0 .zero (.node (-1) .zero .zero)), .le⟩
theorem holds37 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 2) ≥ (0 : ℚ))) : row37.Holds x := by
  norm_num [row37, Row.Holds, Form.eval, one]
  linarith only [h]

def row38 : Row := ⟨(.node 0 (.node 0 (.node (-1) .zero .zero) .zero) .zero), .le⟩
theorem holds38 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 3) ≥ (0 : ℚ))) : row38.Holds x := by
  norm_num [row38, Row.Holds, Form.eval, one]
  linarith only [h]

def row39 : Row := ⟨(.node 0 (.node 0 .zero (.node (-1) .zero .zero)) .zero), .le⟩
theorem holds39 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 5) ≥ (0 : ℚ))) : row39.Holds x := by
  norm_num [row39, Row.Holds, Form.eval, one]
  linarith only [h]

def row40 : Row := ⟨(.node 0 .zero (.node 0 .zero (.node 0 .zero (.node 0 (.node (-1) .zero .zero) .zero)))), .le⟩
theorem holds40 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 22) ≥ (0 : ℚ))) : row40.Holds x := by
  norm_num [row40, Row.Holds, Form.eval, one]
  linarith only [h]

def row41 : Row := ⟨(.node 10485745 (.node 0 (.node 0 (.node 0 .zero (.node 1048576 .zero .zero)) .zero) (.node 0 (.node 0 (.node 8388608 .zero .zero) .zero) .zero)) (.node 0 (.node 0 (.node 0 (.node (-1048576) .zero .zero) .zero) .zero) (.node 0 (.node 0 .zero (.node (-4194304) .zero .zero)) .zero))), .le⟩
theorem holds41 (x : ℕ → ℚ) (one : x 0=1) (h : (((0 : ℚ) + ((-(1048576 : ℚ)) * (x 16)) + ((8388608 : ℚ) * (x 17)) + ((1048576 : ℚ) * (x 23)) + ((-(4194304 : ℚ)) * (x 26))) ≤ (-(10485745 : ℚ)))) : row41.Holds x := by
  norm_num [row41, Row.Holds, Form.eval, one]
  linarith only [h]

def row42 : Row := ⟨(.node (-15) (.node 0 (.node 0 (.node 1048576 .zero (.node (-1048576) .zero .zero)) .zero) (.node 0 (.node 12582912 (.node (-3145728) .zero .zero) .zero) .zero)) (.node 0 (.node 0 (.node 6291456 .zero .zero) .zero) (.node 0 (.node 6291456 .zero .zero) .zero))), .le⟩
theorem holds42 (x : ℕ → ℚ) (one : x 0=1) (h : (((0 : ℚ) + ((1048576 : ℚ) * (x 7)) + ((6291456 : ℚ) * (x 8)) + ((12582912 : ℚ) * (x 9)) + ((6291456 : ℚ) * (x 10)) + ((-(3145728 : ℚ)) * (x 17)) + ((-(1048576 : ℚ)) * (x 23))) ≤ (15 : ℚ))) : row42.Holds x := by
  norm_num [row42, Row.Holds, Form.eval, one]
  linarith only [h]

def row43 : Row := ⟨(.node (-15) (.node 0 (.node 0 (.node (-3145728) (.node 4194304 .zero .zero) (.node (-1048576) .zero .zero)) .zero) (.node 0 (.node 3145728 .zero .zero) (.node 0 (.node (-11534336) .zero .zero) .zero))) (.node 0 (.node 0 (.node 3145728 (.node (-2097152) .zero .zero) .zero) (.node 0 (.node (-5242880) .zero .zero) .zero)) (.node (-8388608) .zero (.node 0 (.node (-8388608) .zero .zero) .zero)))), .le⟩
theorem holds43 (x : ℕ → ℚ) (one : x 0=1) (h : (((0 : ℚ) + ((-(8388608 : ℚ)) * (x 6)) + ((-(3145728 : ℚ)) * (x 7)) + ((3145728 : ℚ) * (x 8)) + ((3145728 : ℚ) * (x 9)) + ((4194304 : ℚ) * (x 15)) + ((-(2097152 : ℚ)) * (x 16)) + ((-(5242880 : ℚ)) * (x 20)) + ((-(11534336 : ℚ)) * (x 21)) + ((-(8388608 : ℚ)) * (x 22)) + ((-(1048576 : ℚ)) * (x 23))) ≤ (15 : ℚ))) : row43.Holds x := by
  norm_num [row43, Row.Holds, Form.eval, one]
  linarith only [h]

def row44 : Row := ⟨(.node (-23877947191765590325652) (.node 4330922814895838 (.node 5962028001004356 .zero .zero) (.node 4708424560 .zero .zero)) (.node 11926129281111996 (.node (-3794857713416986) .zero .zero) .zero)), .le⟩
theorem holds44 (x : ℕ → ℚ) (one : x 0=1) (h : (((-(23877947191765590325652 : ℚ)) + ((4330922814895838 : ℚ) * (x 1)) + ((11926129281111996 : ℚ) * (x 2)) + ((5962028001004356 : ℚ) * (x 3)) + ((-(3794857713416986 : ℚ)) * (x 4)) + ((4708424560 : ℚ) * (x 5))) ≤ (0 : ℚ))) : row44.Holds x := by
  norm_num [row44, Row.Holds, Form.eval, one]
  linarith only [h]

def row45 : Row := ⟨(.node (-23877913270984148265738) (.node 4330922377470696 (.node 5962031793057234 .zero .zero) (.node 9102643680 .zero .zero)) (.node 11926132470788754 (.node (-3794681763687052) .zero .zero) .zero)), .le⟩
theorem holds45 (x : ℕ → ℚ) (one : x 0=1) (h : (((-(23877913270984148265738 : ℚ)) + ((4330922377470696 : ℚ) * (x 1)) + ((11926132470788754 : ℚ) * (x 2)) + ((5962031793057234 : ℚ) * (x 3)) + ((-(3794681763687052 : ℚ)) * (x 4)) + ((9102643680 : ℚ) * (x 5))) ≤ (0 : ℚ))) : row45.Holds x := by
  norm_num [row45, Row.Holds, Form.eval, one]
  linarith only [h]

def row46 : Row := ⟨(.node (-47755894359653189923270) (.node 8661845625460734 (.node 11924055996046670 .zero .zero) (.node 9416849120 .zero .zero)) (.node 23852258550297830 (.node (-7589715423039108) .zero .zero) .zero)), .le⟩
theorem holds46 (x : ℕ → ℚ) (one : x 0=1) (h : (((-(47755894359653189923270 : ℚ)) + ((8661845625460734 : ℚ) * (x 1)) + ((23852258550297830 : ℚ) * (x 2)) + ((11924055996046670 : ℚ) * (x 3)) + ((-(7589715423039108 : ℚ)) * (x 4)) + ((9416849120 : ℚ) * (x 5))) ≤ (0 : ℚ))) : row46.Holds x := by
  norm_num [row46, Row.Holds, Form.eval, one]
  linarith only [h]

def row47 : Row := ⟨(.node (-47755826518090305803442) (.node 8661844750610450 (.node 11924063580152426 .zero .zero) (.node 18205287360 .zero .zero)) (.node 23852264929651346 (.node (-7589363523579240) .zero .zero) .zero)), .le⟩
theorem holds47 (x : ℕ → ℚ) (one : x 0=1) (h : (((-(47755826518090305803442 : ℚ)) + ((8661844750610450 : ℚ) * (x 1)) + ((23852264929651346 : ℚ) * (x 2)) + ((11924063580152426 : ℚ) * (x 3)) + ((-(7589363523579240 : ℚ)) * (x 4)) + ((18205287360 : ℚ) * (x 5))) ≤ (0 : ℚ))) : row47.Holds x := by
  norm_num [row47, Row.Holds, Form.eval, one]
  linarith only [h]

def row48 : Row := ⟨(.node (-15) (.node 0 (.node 0 (.node 2097152 .zero (.node (-1048576) .zero .zero)) .zero) (.node 0 (.node 4194304 .zero .zero) (.node 0 (.node (-4194304) .zero .zero) .zero))) (.node 0 (.node 0 (.node 4194304 (.node (-1048576) .zero .zero) .zero) (.node 0 (.node (-2097152) .zero .zero) .zero)) .zero)), .le⟩
theorem holds48 (x : ℕ → ℚ) (one : x 0=1) (h : (((0 : ℚ) + ((2097152 : ℚ) * (x 7)) + ((4194304 : ℚ) * (x 8)) + ((4194304 : ℚ) * (x 9)) + ((-(1048576 : ℚ)) * (x 16)) + ((-(2097152 : ℚ)) * (x 20)) + ((-(4194304 : ℚ)) * (x 21)) + ((-(1048576 : ℚ)) * (x 23))) ≤ (15 : ℚ))) : row48.Holds x := by
  norm_num [row48, Row.Holds, Form.eval, one]
  linarith only [h]

def row49 : Row := ⟨(.node (-524303) (.node 0 (.node 0 (.node 0 (.node (-1048576) .zero .zero) .zero) .zero) .zero) (.node 0 .zero (.node 0 (.node 0 (.node 1048576 .zero .zero) .zero) .zero))), .le⟩
theorem holds49 (x : ℕ → ℚ) (one : x 0=1) (h : (((0 : ℚ) + ((-(1048576 : ℚ)) * (x 15)) + ((1048576 : ℚ) * (x 18))) ≤ (524303 : ℚ))) : row49.Holds x := by
  norm_num [row49, Row.Holds, Form.eval, one]
  linarith only [h]

def row50 : Row := ⟨(.node (-15) (.node 0 (.node 0 (.node 0 .zero (.node 1048576 .zero .zero)) .zero) .zero) (.node 0 (.node 0 (.node 0 (.node (-1048576) .zero .zero) .zero) .zero) (.node 0 (.node 0 (.node (-4194304) .zero .zero) .zero) .zero))), .le⟩
theorem holds50 (x : ℕ → ℚ) (one : x 0=1) (h : (((0 : ℚ) + ((-(1048576 : ℚ)) * (x 16)) + ((-(4194304 : ℚ)) * (x 18)) + ((1048576 : ℚ) * (x 23))) ≤ (15 : ℚ))) : row50.Holds x := by
  norm_num [row50, Row.Holds, Form.eval, one]
  linarith only [h]

def row51 : Row := ⟨(.node 0 .zero (.node 0 (.node 0 (.node 0 (.node (-1) .zero .zero) .zero) .zero) .zero)), .le⟩
theorem holds51 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 16) ≥ (0 : ℚ))) : row51.Holds x := by
  norm_num [row51, Row.Holds, Form.eval, one]
  linarith only [h]

def row52 : Row := ⟨(.node 0 (.node 0 (.node 0 (.node 0 (.node (-1) .zero .zero) .zero) .zero) .zero) .zero), .le⟩
theorem holds52 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 15) ≥ (0 : ℚ))) : row52.Holds x := by
  norm_num [row52, Row.Holds, Form.eval, one]
  linarith only [h]

def row53 : Row := ⟨(.node 0 (.node 0 (.node 0 (.node (-1) .zero .zero) .zero) .zero) (.node 0 (.node 0 .zero (.node 1 .zero .zero)) .zero)), .le⟩
theorem holds53 (x : ℕ → ℚ) (one : x 0=1) (h : (((0 : ℚ) + ((-(1 : ℚ)) * (x 7)) + ((1 : ℚ) * (x 12))) ≤ (0 : ℚ))) : row53.Holds x := by
  norm_num [row53, Row.Holds, Form.eval, one]
  linarith only [h]

def row54 : Row := ⟨(.node 3670001 (.node 0 (.node 0 (.node (-4194304) (.node (-4194304) .zero .zero) .zero) .zero) (.node 0 .zero (.node 0 (.node (-6291456) .zero .zero) .zero))) (.node 0 (.node 0 (.node 0 (.node (-1048576) .zero .zero) .zero) (.node 0 (.node (-2097152) .zero .zero) .zero)) (.node (-6291456) (.node 0 .zero (.node (-524288) .zero .zero)) .zero))), .le⟩
theorem holds54 (x : ℕ → ℚ) (one : x 0=1) (h : (((0 : ℚ) + ((-(6291456 : ℚ)) * (x 6)) + ((-(4194304 : ℚ)) * (x 7)) + ((-(4194304 : ℚ)) * (x 15)) + ((-(1048576 : ℚ)) * (x 16)) + ((-(2097152 : ℚ)) * (x 20)) + ((-(6291456 : ℚ)) * (x 21)) + ((-(524288 : ℚ)) * (x 26))) ≤ (-(3670001 : ℚ)))) : row54.Holds x := by
  norm_num [row54, Row.Holds, Form.eval, one]
  linarith only [h]

def row55 : Row := ⟨(.node 3145713 (.node 0 (.node 0 (.node (-4194304) (.node (-5242880) .zero .zero) .zero) .zero) (.node 0 (.node 0 (.node (-2097152) .zero .zero) .zero) (.node 0 (.node (-6291456) .zero .zero) .zero))) (.node 0 (.node 0 .zero (.node 0 (.node (-2097152) .zero .zero) .zero)) (.node (-6291456) .zero .zero))), .le⟩
theorem holds55 (x : ℕ → ℚ) (one : x 0=1) (h : (((0 : ℚ) + ((-(6291456 : ℚ)) * (x 6)) + ((-(4194304 : ℚ)) * (x 7)) + ((-(5242880 : ℚ)) * (x 15)) + ((-(2097152 : ℚ)) * (x 17)) + ((-(2097152 : ℚ)) * (x 20)) + ((-(6291456 : ℚ)) * (x 21))) ≤ (-(3145713 : ℚ)))) : row55.Holds x := by
  norm_num [row55, Row.Holds, Form.eval, one]
  linarith only [h]

namespace b0_native
private def inputs : Array Row := #[row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20]
private def weights : Weights := [(0,14330541),(1,14660073947136),(2,105553015603200),(3,10262098739200),(4,26388253900800),(5,85028818124800),(6,30786296217600),(7,2446675),(8,5592400),(9,19573400),(10,8388600),(11,19573400),(12,58720200),(13,30758200),(14,25165800),(15,8388600),(16,5592400),(17,184717777305600),(18,28661082),(19,-16777216),(20,2446675)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row0.Holds x)
    (h1 : row1.Holds x)
    (h2 : row2.Holds x)
    (h3 : row3.Holds x)
    (h4 : row4.Holds x)
    (h5 : row5.Holds x)
    (h6 : row6.Holds x)
    (h7 : row7.Holds x)
    (h8 : row8.Holds x)
    (h9 : row9.Holds x)
    (h10 : row10.Holds x)
    (h11 : row11.Holds x)
    (h12 : row12.Holds x)
    (h13 : row13.Holds x)
    (h14 : row14.Holds x)
    (h15 : row15.Holds x)
    (h16 : row16.Holds x)
    (h17 : row17.Holds x)
    (h18 : row18.Holds x)
    (h19 : row19.Holds x)
    (h20 : row20.Holds x)
    : False := by
  apply positive_constant x one 34806468937678 (by decide)
  apply checked_nonpos inputs (fun j => j < 21) weights (.node 34806468937678 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
end b0_native

namespace b1_native
private def inputs : Array Row := #[row21,row0,row2,row3,row4,row5,row22,row23,row6,row7,row24,row9,row11,row12,row25,row13,row17,row26,row18,row19,row20]
private def weights : Weights := [(0,1398104),(1,1048575),(2,23456225689600),(3,1466014105600),(4,2932028211200),(5,8796084633600),(6,2932028211200),(7,5864056422400),(8,24922239795200),(9,3145725),(10,4194300),(11,11184800),(12,11184800),(13,4194300),(14,1398100),(15,4194300),(16,10262098739200),(17,2932028211200),(18,2097150),(19,-4194304),(20,1747625)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row21.Holds x)
    (h1 : row0.Holds x)
    (h2 : row2.Holds x)
    (h3 : row3.Holds x)
    (h4 : row4.Holds x)
    (h5 : row5.Holds x)
    (h6 : row22.Holds x)
    (h7 : row23.Holds x)
    (h8 : row6.Holds x)
    (h9 : row7.Holds x)
    (h10 : row24.Holds x)
    (h11 : row9.Holds x)
    (h12 : row11.Holds x)
    (h13 : row12.Holds x)
    (h14 : row25.Holds x)
    (h15 : row13.Holds x)
    (h16 : row17.Holds x)
    (h17 : row26.Holds x)
    (h18 : row18.Holds x)
    (h19 : row19.Holds x)
    (h20 : row20.Holds x)
    : False := by
  apply positive_constant x one 2454372446990 (by decide)
  apply checked_nonpos inputs (fun j => j < 21) weights (.node 2454372446990 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
end b1_native

namespace b3_0
private def inputs : Array Row := #[row27,row28,row29,row30,row23,row6,row31,row32,row33,row18,row34,row20,row35]
private def weights : Weights := [(0,80),(1,2260),(2,160),(3,335544320),(4,335544320),(5,671088640),(6,335544320),(7,160),(8,160),(9,-160),(10,80),(11,80),(12,1)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row27.Holds x)
    (h1 : row28.Holds x)
    (h2 : row29.Holds x)
    (h3 : row30.Holds x)
    (h4 : row23.Holds x)
    (h5 : row6.Holds x)
    (h6 : row31.Holds x)
    (h7 : row32.Holds x)
    (h8 : row33.Holds x)
    (h9 : row18.Holds x)
    (h10 : row34.Holds x)
    (h11 : row20.Holds x)
    (h12 : row35.Holds x)
    : False := by
  apply positive_constant x one 85815559 (by decide)
  apply checked_nonpos inputs (fun j => j < 13) weights (.node 85815559 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
end b3_0

namespace b3_1
private def inputs : Array Row := #[row27,row28,row29,row30,row23,row6,row31,row32,row33,row18,row34,row20,row36]
private def weights : Weights := [(0,79),(1,2260),(2,160),(3,335544320),(4,335544320),(5,671088640),(6,335544320),(7,160),(8,160),(9,-160),(10,80),(11,80),(12,1)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row27.Holds x)
    (h1 : row28.Holds x)
    (h2 : row29.Holds x)
    (h3 : row30.Holds x)
    (h4 : row23.Holds x)
    (h5 : row6.Holds x)
    (h6 : row31.Holds x)
    (h7 : row32.Holds x)
    (h8 : row33.Holds x)
    (h9 : row18.Holds x)
    (h10 : row34.Holds x)
    (h11 : row20.Holds x)
    (h12 : row36.Holds x)
    : False := by
  apply positive_constant x one 85815560 (by decide)
  apply checked_nonpos inputs (fun j => j < 13) weights (.node 85815560 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
end b3_1

namespace b3_2
private def inputs : Array Row := #[row37,row38,row39,row1,row2,row4,row40,row41,row24,row42,row12,row43,row17,row26,row32,row33,row18,row19,row44]
private def weights : Weights := [(0,52196107839612694832312),(1,6408772104544491978782),(2,46902839418552320),(3,60404953160356466413866582016),(4,139682266611847438660114841600),(5,23809477263383086135246848000),(6,11904738631691543067623424000),(7,8325711882820572773225),(8,15894540867202911657975),(9,8325711882820572773225),(10,3784414492191169442375),(11,3784414492191169442375),(12,107936296927336657146452377600),(13,43650708316202324581285888000),(14,-66605695062564582185800),(15,-52981802890676372193250),(16,37802368856187330363392),(17,-43142366354746073153536),(18,9961472)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row37.Holds x)
    (h1 : row38.Holds x)
    (h2 : row39.Holds x)
    (h3 : row1.Holds x)
    (h4 : row2.Holds x)
    (h5 : row4.Holds x)
    (h6 : row40.Holds x)
    (h7 : row41.Holds x)
    (h8 : row24.Holds x)
    (h9 : row42.Holds x)
    (h10 : row12.Holds x)
    (h11 : row43.Holds x)
    (h12 : row17.Holds x)
    (h13 : row26.Holds x)
    (h14 : row32.Holds x)
    (h15 : row33.Holds x)
    (h16 : row18.Holds x)
    (h17 : row19.Holds x)
    (h18 : row44.Holds x)
    : False := by
  apply positive_constant x one 1028317785787813901915424231 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 1028317785787813901915424231 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
end b3_2

namespace b3_3
private def inputs : Array Row := #[row37,row38,row39,row1,row2,row4,row40,row41,row24,row42,row12,row43,row17,row26,row32,row33,row18,row19,row45]
private def weights : Weights := [(0,13049036585173352508072),(1,1602203807539713802362),(2,22668932536074240),(3,15102153692272601644692144128),(4,34920563125969003926572236800),(5,5952368714653807487483904000),(6,2976184357326903743741952000),(7,2081427760479986901675),(8,3973634815461793175925),(9,2081427760479986901675),(10,946103527490903137125),(11,946103527490903137125),(12,26984071506430593943260364800),(13,10912675976865313727053824000),(14,-16651422083839895213400),(15,-13245449384872643919750),(16,9450154034469796315136),(17,-10785590499336942256128),(18,2490368)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row37.Holds x)
    (h1 : row38.Holds x)
    (h2 : row39.Holds x)
    (h3 : row1.Holds x)
    (h4 : row2.Holds x)
    (h5 : row4.Holds x)
    (h6 : row40.Holds x)
    (h7 : row41.Holds x)
    (h8 : row24.Holds x)
    (h9 : row42.Holds x)
    (h10 : row12.Holds x)
    (h11 : row43.Holds x)
    (h12 : row17.Holds x)
    (h13 : row26.Holds x)
    (h14 : row32.Holds x)
    (h15 : row33.Holds x)
    (h16 : row18.Holds x)
    (h17 : row19.Holds x)
    (h18 : row45.Holds x)
    : False := by
  apply positive_constant x one 257157889731412722573622341 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 257157889731412722573622341 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
end b3_3

namespace b3_4
private def inputs : Array Row := #[row37,row38,row39,row1,row2,row4,row40,row41,row24,row42,row12,row43,row17,row26,row32,row33,row18,row19,row46]
private def weights : Weights := [(0,104392215627029250946360),(1,12817544202680307100990),(2,93805678837104640),(3,120809906260307492234695016448),(4,279364533084011991944449228800),(5,47618954502956589535985664000),(6,23809477251478294767992832000),(7,16651423757315396782425),(8,31789081718511212039175),(9,16651423757315396782425),(10,7568828980597907628375),(11,7568828980597907628375),(12,215872593746736539229801676800),(13,87301416588753747482640384000),(14,-133211390058523174259400),(15,-105963605728370706797250),(16,75604737674572229246976),(17,-86284732666349588840448),(18,9961472)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row37.Holds x)
    (h1 : row38.Holds x)
    (h2 : row39.Holds x)
    (h3 : row1.Holds x)
    (h4 : row2.Holds x)
    (h5 : row4.Holds x)
    (h6 : row40.Holds x)
    (h7 : row41.Holds x)
    (h8 : row24.Holds x)
    (h9 : row42.Holds x)
    (h10 : row12.Holds x)
    (h11 : row43.Holds x)
    (h12 : row17.Holds x)
    (h13 : row26.Holds x)
    (h14 : row32.Holds x)
    (h15 : row33.Holds x)
    (h16 : row18.Holds x)
    (h17 : row19.Holds x)
    (h18 : row46.Holds x)
    : False := by
  apply positive_constant x one 2056635570546685479073663735 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 2056635570546685479073663735 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
end b3_4

namespace b3_5
private def inputs : Array Row := #[row37,row38,row39,row1,row2,row4,row40,row41,row24,row42,row12,row43,row17,row26,row32,row33,row18,row19,row47]
private def weights : Weights := [(0,104392292629190681346312),(1,12817630453909033562322),(2,181351460288593920),(3,120817229477775372564499005440),(4,279364504868069146036797440000),(5,47618949693420877165363200000),(6,23809474846710438582681600000),(7,16651422075514146449375),(8,31789078507799734130625),(9,16651422075514146449375),(10,7568828216142793840625),(11,7568828216142793840625),(12,215872571943507976482979840000),(13,87301407771271608136499200000),(14,-133211376604113171595000),(15,-105963595025999113768750),(16,75601232237955939041280),(17,-86284723951552980582400),(18,9961472)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row37.Holds x)
    (h1 : row38.Holds x)
    (h2 : row39.Holds x)
    (h3 : row1.Holds x)
    (h4 : row2.Holds x)
    (h5 : row4.Holds x)
    (h6 : row40.Holds x)
    (h7 : row41.Holds x)
    (h8 : row24.Holds x)
    (h9 : row42.Holds x)
    (h10 : row12.Holds x)
    (h11 : row43.Holds x)
    (h12 : row17.Holds x)
    (h13 : row26.Holds x)
    (h14 : row32.Holds x)
    (h15 : row33.Holds x)
    (h16 : row18.Holds x)
    (h17 : row19.Holds x)
    (h18 : row47.Holds x)
    : False := by
  apply positive_constant x one 2057263116822359455831794001 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 2057263116822359455831794001 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
end b3_5

namespace b4_native
private def inputs : Array Row := #[row21,row0,row2,row3,row4,row5,row40,row6,row7,row24,row9,row11,row12,row25,row48,row17,row26,row18,row19,row20]
private def weights : Weights := [(0,2097158),(1,5242875),(2,35184338534400),(3,4398042316800),(4,8796084633600),(5,26388253900800),(6,8796084633600),(7,13194126950400),(8,1048575),(9,8388600),(10,8388600),(11,8388600),(12,8388600),(13,8388600),(14,8388600),(15,52776507801600),(16,17592169267200),(17,10485750),(18,-8388608),(19,1048575)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row21.Holds x)
    (h1 : row0.Holds x)
    (h2 : row2.Holds x)
    (h3 : row3.Holds x)
    (h4 : row4.Holds x)
    (h5 : row5.Holds x)
    (h6 : row40.Holds x)
    (h7 : row6.Holds x)
    (h8 : row7.Holds x)
    (h9 : row24.Holds x)
    (h10 : row9.Holds x)
    (h11 : row11.Holds x)
    (h12 : row12.Holds x)
    (h13 : row25.Holds x)
    (h14 : row48.Holds x)
    (h15 : row17.Holds x)
    (h16 : row26.Holds x)
    (h17 : row18.Holds x)
    (h18 : row19.Holds x)
    (h19 : row20.Holds x)
    : False := by
  apply positive_constant x one 8258068905530 (by decide)
  apply checked_nonpos inputs (fun j => j < 20) weights (.node 8258068905530 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
end b4_native

namespace b5_native
private def inputs : Array Row := #[row21,row0,row2,row3,row4,row5,row40,row6,row7,row24,row9,row11,row12,row25,row48,row17,row26,row18,row19,row20]
private def weights : Weights := [(0,2097158),(1,5242875),(2,35184338534400),(3,4398042316800),(4,8796084633600),(5,26388253900800),(6,8796084633600),(7,13194126950400),(8,1048575),(9,8388600),(10,8388600),(11,8388600),(12,8388600),(13,8388600),(14,8388600),(15,52776507801600),(16,17592169267200),(17,10485750),(18,-8388608),(19,1048575)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row21.Holds x)
    (h1 : row0.Holds x)
    (h2 : row2.Holds x)
    (h3 : row3.Holds x)
    (h4 : row4.Holds x)
    (h5 : row5.Holds x)
    (h6 : row40.Holds x)
    (h7 : row6.Holds x)
    (h8 : row7.Holds x)
    (h9 : row24.Holds x)
    (h10 : row9.Holds x)
    (h11 : row11.Holds x)
    (h12 : row12.Holds x)
    (h13 : row25.Holds x)
    (h14 : row48.Holds x)
    (h15 : row17.Holds x)
    (h16 : row26.Holds x)
    (h17 : row18.Holds x)
    (h18 : row19.Holds x)
    (h19 : row20.Holds x)
    : False := by
  apply positive_constant x one 8258068905530 (by decide)
  apply checked_nonpos inputs (fun j => j < 20) weights (.node 8258068905530 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
end b5_native

namespace b6_native
private def inputs : Array Row := #[row0,row1,row2,row4,row5,row8,row24,row10,row49,row50,row13,row14,row15,row16,row17,row18,row19]
private def weights : Weights := [(0,4194304),(1,8796067856384),(2,26388253900800),(3,6597063475200),(4,26388253900800),(5,6291450),(6,22020075),(7,2097150),(8,117440400),(9,29360100),(10,12582900),(11,13631475),(12,2097150),(13,6291450),(14,92358888652800),(15,8388608),(16,-4194304)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row0.Holds x)
    (h1 : row1.Holds x)
    (h2 : row2.Holds x)
    (h3 : row4.Holds x)
    (h4 : row5.Holds x)
    (h5 : row8.Holds x)
    (h6 : row24.Holds x)
    (h7 : row10.Holds x)
    (h8 : row49.Holds x)
    (h9 : row50.Holds x)
    (h10 : row13.Holds x)
    (h11 : row14.Holds x)
    (h12 : row15.Holds x)
    (h13 : row16.Holds x)
    (h14 : row17.Holds x)
    (h15 : row18.Holds x)
    (h16 : row19.Holds x)
    : False := by
  apply positive_constant x one 15333250304982 (by decide)
  apply checked_nonpos inputs (fun j => j < 17) weights (.node 15333250304982 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
end b6_native

namespace b7_native
private def inputs : Array Row := #[row21,row0,row2,row3,row4,row5,row22,row23,row6,row7,row24,row9,row49,row11,row50,row25,row13,row17,row26,row18,row19,row20]
private def weights : Weights := [(0,1398104),(1,1048575),(2,23456225689600),(3,1466014105600),(4,2932028211200),(5,8796084633600),(6,2932028211200),(7,5864056422400),(8,24922239795200),(9,3145725),(10,8388600),(11,11184800),(12,16777200),(13,11184800),(14,4194300),(15,1398100),(16,4194300),(17,10262098739200),(18,2932028211200),(19,2097150),(20,-4194304),(21,1747625)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row21.Holds x)
    (h1 : row0.Holds x)
    (h2 : row2.Holds x)
    (h3 : row3.Holds x)
    (h4 : row4.Holds x)
    (h5 : row5.Holds x)
    (h6 : row22.Holds x)
    (h7 : row23.Holds x)
    (h8 : row6.Holds x)
    (h9 : row7.Holds x)
    (h10 : row24.Holds x)
    (h11 : row9.Holds x)
    (h12 : row49.Holds x)
    (h13 : row11.Holds x)
    (h14 : row50.Holds x)
    (h15 : row25.Holds x)
    (h16 : row13.Holds x)
    (h17 : row17.Holds x)
    (h18 : row26.Holds x)
    (h19 : row18.Holds x)
    (h20 : row19.Holds x)
    (h21 : row20.Holds x)
    : False := by
  apply positive_constant x one 2454057874490 (by decide)
  apply checked_nonpos inputs (fun j => j < 22) weights (.node 2454057874490 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
  · exact h21
end b7_native

namespace b9_0
private def inputs : Array Row := #[row27,row28,row29,row30,row23,row6,row31,row32,row33,row18,row34,row20,row35]
private def weights : Weights := [(0,80),(1,2260),(2,160),(3,335544320),(4,335544320),(5,671088640),(6,335544320),(7,160),(8,160),(9,-160),(10,80),(11,80),(12,1)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row27.Holds x)
    (h1 : row28.Holds x)
    (h2 : row29.Holds x)
    (h3 : row30.Holds x)
    (h4 : row23.Holds x)
    (h5 : row6.Holds x)
    (h6 : row31.Holds x)
    (h7 : row32.Holds x)
    (h8 : row33.Holds x)
    (h9 : row18.Holds x)
    (h10 : row34.Holds x)
    (h11 : row20.Holds x)
    (h12 : row35.Holds x)
    : False := by
  apply positive_constant x one 85815559 (by decide)
  apply checked_nonpos inputs (fun j => j < 13) weights (.node 85815559 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
end b9_0

namespace b9_1
private def inputs : Array Row := #[row27,row28,row29,row30,row23,row6,row31,row32,row33,row18,row34,row20,row36]
private def weights : Weights := [(0,79),(1,2260),(2,160),(3,335544320),(4,335544320),(5,671088640),(6,335544320),(7,160),(8,160),(9,-160),(10,80),(11,80),(12,1)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row27.Holds x)
    (h1 : row28.Holds x)
    (h2 : row29.Holds x)
    (h3 : row30.Holds x)
    (h4 : row23.Holds x)
    (h5 : row6.Holds x)
    (h6 : row31.Holds x)
    (h7 : row32.Holds x)
    (h8 : row33.Holds x)
    (h9 : row18.Holds x)
    (h10 : row34.Holds x)
    (h11 : row20.Holds x)
    (h12 : row36.Holds x)
    : False := by
  apply positive_constant x one 85815560 (by decide)
  apply checked_nonpos inputs (fun j => j < 13) weights (.node 85815560 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
end b9_1

namespace b9_2
private def inputs : Array Row := #[row37,row38,row39,row1,row2,row4,row40,row41,row24,row42,row49,row50,row43,row17,row26,row32,row33,row18,row19,row44]
private def weights : Weights := [(0,52196107839612694832312),(1,6408772104544491978782),(2,46902839418552320),(3,60404953160356466413866582016),(4,139682266611847438660114841600),(5,23809477263383086135246848000),(6,11904738631691543067623424000),(7,8325711882820572773225),(8,19678955359394081100350),(9,8325711882820572773225),(10,15137657968764677769500),(11,3784414492191169442375),(12,3784414492191169442375),(13,107936296927336657146452377600),(14,43650708316202324581285888000),(15,-66605695062564582185800),(16,-52981802890676372193250),(17,37802368856187330363392),(18,-43142366354746073153536),(19,9961472)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row37.Holds x)
    (h1 : row38.Holds x)
    (h2 : row39.Holds x)
    (h3 : row1.Holds x)
    (h4 : row2.Holds x)
    (h5 : row4.Holds x)
    (h6 : row40.Holds x)
    (h7 : row41.Holds x)
    (h8 : row24.Holds x)
    (h9 : row42.Holds x)
    (h10 : row49.Holds x)
    (h11 : row50.Holds x)
    (h12 : row43.Holds x)
    (h13 : row17.Holds x)
    (h14 : row26.Holds x)
    (h15 : row32.Holds x)
    (h16 : row33.Holds x)
    (h17 : row18.Holds x)
    (h18 : row19.Holds x)
    (h19 : row44.Holds x)
    : False := by
  apply positive_constant x one 1028033954700899564207246106 (by decide)
  apply checked_nonpos inputs (fun j => j < 20) weights (.node 1028033954700899564207246106 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
end b9_2

namespace b9_3
private def inputs : Array Row := #[row37,row38,row39,row1,row2,row4,row40,row41,row24,row42,row49,row50,row43,row17,row26,row32,row33,row18,row19,row45]
private def weights : Weights := [(0,13049036585173352508072),(1,1602203807539713802362),(2,22668932536074240),(3,15102153692272601644692144128),(4,34920563125969003926572236800),(5,5952368714653807487483904000),(6,2976184357326903743741952000),(7,2081427760479986901675),(8,4919738342952696313050),(9,2081427760479986901675),(10,3784414109963612548500),(11,946103527490903137125),(12,946103527490903137125),(13,26984071506430593943260364800),(14,10912675976865313727053824000),(15,-16651422083839895213400),(16,-13245449384872643919750),(17,9450154034469796315136),(18,-10785590499336942256128),(19,2490368)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row37.Holds x)
    (h1 : row38.Holds x)
    (h2 : row39.Holds x)
    (h3 : row1.Holds x)
    (h4 : row2.Holds x)
    (h5 : row4.Holds x)
    (h6 : row40.Holds x)
    (h7 : row41.Holds x)
    (h8 : row24.Holds x)
    (h9 : row42.Holds x)
    (h10 : row49.Holds x)
    (h11 : row50.Holds x)
    (h12 : row43.Holds x)
    (h13 : row17.Holds x)
    (h14 : row26.Holds x)
    (h15 : row32.Holds x)
    (h16 : row33.Holds x)
    (h17 : row18.Holds x)
    (h18 : row19.Holds x)
    (h19 : row45.Holds x)
    : False := by
  apply positive_constant x one 257086931966850904838337966 (by decide)
  apply checked_nonpos inputs (fun j => j < 20) weights (.node 257086931966850904838337966 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
end b9_3

namespace b9_4
private def inputs : Array Row := #[row37,row38,row39,row1,row2,row4,row40,row41,row24,row42,row49,row50,row43,row17,row26,row32,row33,row18,row19,row46]
private def weights : Weights := [(0,104392215627029250946360),(1,12817544202680307100990),(2,93805678837104640),(3,120809906260307492234695016448),(4,279364533084011991944449228800),(5,47618954502956589535985664000),(6,23809477251478294767992832000),(7,16651423757315396782425),(8,39357910699109119667550),(9,16651423757315396782425),(10,30275315922391630513500),(11,7568828980597907628375),(12,7568828980597907628375),(13,215872593746736539229801676800),(14,87301416588753747482640384000),(15,-133211390058523174259400),(16,-105963605728370706797250),(17,75604737674572229246976),(18,-86284732666349588840448),(19,9961472)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row37.Holds x)
    (h1 : row38.Holds x)
    (h2 : row39.Holds x)
    (h3 : row1.Holds x)
    (h4 : row2.Holds x)
    (h5 : row4.Holds x)
    (h6 : row40.Holds x)
    (h7 : row41.Holds x)
    (h8 : row24.Holds x)
    (h9 : row42.Holds x)
    (h10 : row49.Holds x)
    (h11 : row50.Holds x)
    (h12 : row43.Holds x)
    (h13 : row17.Holds x)
    (h14 : row26.Holds x)
    (h15 : row32.Holds x)
    (h16 : row33.Holds x)
    (h17 : row18.Holds x)
    (h18 : row19.Holds x)
    (h19 : row46.Holds x)
    : False := by
  apply positive_constant x one 2056067908373140636001535610 (by decide)
  apply checked_nonpos inputs (fun j => j < 20) weights (.node 2056067908373140636001535610 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
end b9_4

namespace b9_5
private def inputs : Array Row := #[row37,row38,row39,row1,row2,row4,row40,row41,row24,row42,row49,row50,row43,row17,row26,row32,row33,row18,row19,row47]
private def weights : Weights := [(0,104392292629190681346312),(1,12817630453909033562322),(2,181351460288593920),(3,120817229477775372564499005440),(4,279364504868069146036797440000),(5,47618949693420877165363200000),(6,23809474846710438582681600000),(7,16651422075514146449375),(8,39357906723942527971250),(9,16651422075514146449375),(10,30275312864571175362500),(11,7568828216142793840625),(12,7568828216142793840625),(13,215872571943507976482979840000),(14,87301407771271608136499200000),(15,-133211376604113171595000),(16,-105963595025999113768750),(17,75601232237955939041280),(18,-86284723951552980582400),(19,9961472)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row37.Holds x)
    (h1 : row38.Holds x)
    (h2 : row39.Holds x)
    (h3 : row1.Holds x)
    (h4 : row2.Holds x)
    (h5 : row4.Holds x)
    (h6 : row40.Holds x)
    (h7 : row41.Holds x)
    (h8 : row24.Holds x)
    (h9 : row42.Holds x)
    (h10 : row49.Holds x)
    (h11 : row50.Holds x)
    (h12 : row43.Holds x)
    (h13 : row17.Holds x)
    (h14 : row26.Holds x)
    (h15 : row32.Holds x)
    (h16 : row33.Holds x)
    (h17 : row18.Holds x)
    (h18 : row19.Holds x)
    (h19 : row47.Holds x)
    : False := by
  apply positive_constant x one 2056695454706148746293747126 (by decide)
  apply checked_nonpos inputs (fun j => j < 20) weights (.node 2056695454706148746293747126 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
end b9_5

namespace b10_native
private def inputs : Array Row := #[row21,row0,row2,row3,row4,row5,row40,row6,row7,row24,row9,row49,row11,row50,row25,row48,row17,row26,row18,row19,row20]
private def weights : Weights := [(0,2097158),(1,5242875),(2,35184338534400),(3,4398042316800),(4,8796084633600),(5,26388253900800),(6,8796084633600),(7,13194126950400),(8,1048575),(9,16777200),(10,8388600),(11,33554400),(12,8388600),(13,8388600),(14,8388600),(15,8388600),(16,52776507801600),(17,17592169267200),(18,10485750),(19,-8388608),(20,1048575)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row21.Holds x)
    (h1 : row0.Holds x)
    (h2 : row2.Holds x)
    (h3 : row3.Holds x)
    (h4 : row4.Holds x)
    (h5 : row5.Holds x)
    (h6 : row40.Holds x)
    (h7 : row6.Holds x)
    (h8 : row7.Holds x)
    (h9 : row24.Holds x)
    (h10 : row9.Holds x)
    (h11 : row49.Holds x)
    (h12 : row11.Holds x)
    (h13 : row50.Holds x)
    (h14 : row25.Holds x)
    (h15 : row48.Holds x)
    (h16 : row17.Holds x)
    (h17 : row26.Holds x)
    (h18 : row18.Holds x)
    (h19 : row19.Holds x)
    (h20 : row20.Holds x)
    : False := by
  apply positive_constant x one 8257439760530 (by decide)
  apply checked_nonpos inputs (fun j => j < 21) weights (.node 8257439760530 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
end b10_native

namespace b11_native
private def inputs : Array Row := #[row21,row0,row2,row3,row4,row5,row40,row6,row7,row24,row9,row49,row11,row50,row25,row48,row17,row26,row18,row19,row20]
private def weights : Weights := [(0,2097158),(1,5242875),(2,35184338534400),(3,4398042316800),(4,8796084633600),(5,26388253900800),(6,8796084633600),(7,13194126950400),(8,1048575),(9,16777200),(10,8388600),(11,33554400),(12,8388600),(13,8388600),(14,8388600),(15,8388600),(16,52776507801600),(17,17592169267200),(18,10485750),(19,-8388608),(20,1048575)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row21.Holds x)
    (h1 : row0.Holds x)
    (h2 : row2.Holds x)
    (h3 : row3.Holds x)
    (h4 : row4.Holds x)
    (h5 : row5.Holds x)
    (h6 : row40.Holds x)
    (h7 : row6.Holds x)
    (h8 : row7.Holds x)
    (h9 : row24.Holds x)
    (h10 : row9.Holds x)
    (h11 : row49.Holds x)
    (h12 : row11.Holds x)
    (h13 : row50.Holds x)
    (h14 : row25.Holds x)
    (h15 : row48.Holds x)
    (h16 : row17.Holds x)
    (h17 : row26.Holds x)
    (h18 : row18.Holds x)
    (h19 : row19.Holds x)
    (h20 : row20.Holds x)
    : False := by
  apply positive_constant x one 8257439760530 (by decide)
  apply checked_nonpos inputs (fun j => j < 21) weights (.node 8257439760530 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
end b11_native

namespace b12_native
private def inputs : Array Row := #[row21,row0,row2,row51,row4,row5,row8,row10,row12,row13,row14,row15,row16,row17,row18,row19]
private def weights : Weights := [(0,104858),(1,419430),(2,1759216926720),(3,513104936960),(4,439804231680),(5,1759216926720),(6,419430),(7,139810),(8,1957340),(9,838860),(10,908765),(11,139810),(12,419430),(13,6157259243520),(14,838860),(15,-524288)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row21.Holds x)
    (h1 : row0.Holds x)
    (h2 : row2.Holds x)
    (h3 : row51.Holds x)
    (h4 : row4.Holds x)
    (h5 : row5.Holds x)
    (h6 : row8.Holds x)
    (h7 : row10.Holds x)
    (h8 : row12.Holds x)
    (h9 : row13.Holds x)
    (h10 : row14.Holds x)
    (h11 : row15.Holds x)
    (h12 : row16.Holds x)
    (h13 : row17.Holds x)
    (h14 : row18.Holds x)
    (h15 : row19.Holds x)
    : False := by
  apply positive_constant x one 952602661145 (by decide)
  apply checked_nonpos inputs (fun j => j < 16) weights (.node 952602661145 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
end b12_native

namespace b13_native
private def inputs : Array Row := #[row21,row0,row2,row30,row52,row4,row5,row40,row23,row6,row24,row12,row13,row17,row18,row19,row34,row20]
private def weights : Weights := [(0,2),(1,1048575),(2,8796084633600),(3,4398042316800),(4,2199021158400),(5,4398042316800),(6,4398042316800),(7,4398042316800),(8,4398042316800),(9,8796084633600),(10,2097150),(11,2097150),(12,2097150),(13,2199021158400),(14,2097150),(15,-2097152),(16,1048575),(17,1048575)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row21.Holds x)
    (h1 : row0.Holds x)
    (h2 : row2.Holds x)
    (h3 : row30.Holds x)
    (h4 : row52.Holds x)
    (h5 : row4.Holds x)
    (h6 : row5.Holds x)
    (h7 : row40.Holds x)
    (h8 : row23.Holds x)
    (h9 : row6.Holds x)
    (h10 : row24.Holds x)
    (h11 : row12.Holds x)
    (h12 : row13.Holds x)
    (h13 : row17.Holds x)
    (h14 : row18.Holds x)
    (h15 : row19.Holds x)
    (h16 : row34.Holds x)
    (h17 : row20.Holds x)
    : False := by
  apply positive_constant x one 332840178320 (by decide)
  apply checked_nonpos inputs (fun j => j < 18) weights (.node 332840178320 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
end b13_native

namespace b15_0
private def inputs : Array Row := #[row27,row28,row29,row30,row23,row6,row31,row32,row33,row18,row34,row20,row35]
private def weights : Weights := [(0,80),(1,2260),(2,160),(3,335544320),(4,335544320),(5,671088640),(6,335544320),(7,160),(8,160),(9,-160),(10,80),(11,80),(12,1)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row27.Holds x)
    (h1 : row28.Holds x)
    (h2 : row29.Holds x)
    (h3 : row30.Holds x)
    (h4 : row23.Holds x)
    (h5 : row6.Holds x)
    (h6 : row31.Holds x)
    (h7 : row32.Holds x)
    (h8 : row33.Holds x)
    (h9 : row18.Holds x)
    (h10 : row34.Holds x)
    (h11 : row20.Holds x)
    (h12 : row35.Holds x)
    : False := by
  apply positive_constant x one 85815559 (by decide)
  apply checked_nonpos inputs (fun j => j < 13) weights (.node 85815559 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
end b15_0

namespace b15_1
private def inputs : Array Row := #[row27,row28,row29,row30,row23,row6,row31,row32,row33,row18,row34,row20,row36]
private def weights : Weights := [(0,79),(1,2260),(2,160),(3,335544320),(4,335544320),(5,671088640),(6,335544320),(7,160),(8,160),(9,-160),(10,80),(11,80),(12,1)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row27.Holds x)
    (h1 : row28.Holds x)
    (h2 : row29.Holds x)
    (h3 : row30.Holds x)
    (h4 : row23.Holds x)
    (h5 : row6.Holds x)
    (h6 : row31.Holds x)
    (h7 : row32.Holds x)
    (h8 : row33.Holds x)
    (h9 : row18.Holds x)
    (h10 : row34.Holds x)
    (h11 : row20.Holds x)
    (h12 : row36.Holds x)
    : False := by
  apply positive_constant x one 85815560 (by decide)
  apply checked_nonpos inputs (fun j => j < 13) weights (.node 85815560 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
end b15_1

namespace b15_2
private def inputs : Array Row := #[row37,row38,row39,row1,row2,row4,row40,row41,row24,row42,row12,row43,row17,row26,row32,row33,row18,row19,row44]
private def weights : Weights := [(0,52196107839612694832312),(1,6408772104544491978782),(2,46902839418552320),(3,60404953160356466413866582016),(4,139682266611847438660114841600),(5,23809477263383086135246848000),(6,11904738631691543067623424000),(7,8325711882820572773225),(8,15894540867202911657975),(9,8325711882820572773225),(10,3784414492191169442375),(11,3784414492191169442375),(12,107936296927336657146452377600),(13,43650708316202324581285888000),(14,-66605695062564582185800),(15,-52981802890676372193250),(16,37802368856187330363392),(17,-43142366354746073153536),(18,9961472)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row37.Holds x)
    (h1 : row38.Holds x)
    (h2 : row39.Holds x)
    (h3 : row1.Holds x)
    (h4 : row2.Holds x)
    (h5 : row4.Holds x)
    (h6 : row40.Holds x)
    (h7 : row41.Holds x)
    (h8 : row24.Holds x)
    (h9 : row42.Holds x)
    (h10 : row12.Holds x)
    (h11 : row43.Holds x)
    (h12 : row17.Holds x)
    (h13 : row26.Holds x)
    (h14 : row32.Holds x)
    (h15 : row33.Holds x)
    (h16 : row18.Holds x)
    (h17 : row19.Holds x)
    (h18 : row44.Holds x)
    : False := by
  apply positive_constant x one 1028317785787813901915424231 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 1028317785787813901915424231 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
end b15_2

namespace b15_3
private def inputs : Array Row := #[row37,row38,row39,row1,row2,row4,row40,row41,row24,row42,row12,row43,row17,row26,row32,row33,row18,row19,row45]
private def weights : Weights := [(0,13049036585173352508072),(1,1602203807539713802362),(2,22668932536074240),(3,15102153692272601644692144128),(4,34920563125969003926572236800),(5,5952368714653807487483904000),(6,2976184357326903743741952000),(7,2081427760479986901675),(8,3973634815461793175925),(9,2081427760479986901675),(10,946103527490903137125),(11,946103527490903137125),(12,26984071506430593943260364800),(13,10912675976865313727053824000),(14,-16651422083839895213400),(15,-13245449384872643919750),(16,9450154034469796315136),(17,-10785590499336942256128),(18,2490368)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row37.Holds x)
    (h1 : row38.Holds x)
    (h2 : row39.Holds x)
    (h3 : row1.Holds x)
    (h4 : row2.Holds x)
    (h5 : row4.Holds x)
    (h6 : row40.Holds x)
    (h7 : row41.Holds x)
    (h8 : row24.Holds x)
    (h9 : row42.Holds x)
    (h10 : row12.Holds x)
    (h11 : row43.Holds x)
    (h12 : row17.Holds x)
    (h13 : row26.Holds x)
    (h14 : row32.Holds x)
    (h15 : row33.Holds x)
    (h16 : row18.Holds x)
    (h17 : row19.Holds x)
    (h18 : row45.Holds x)
    : False := by
  apply positive_constant x one 257157889731412722573622341 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 257157889731412722573622341 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
end b15_3

namespace b15_4
private def inputs : Array Row := #[row37,row38,row39,row1,row2,row4,row40,row41,row24,row42,row12,row43,row17,row26,row32,row33,row18,row19,row46]
private def weights : Weights := [(0,104392215627029250946360),(1,12817544202680307100990),(2,93805678837104640),(3,120809906260307492234695016448),(4,279364533084011991944449228800),(5,47618954502956589535985664000),(6,23809477251478294767992832000),(7,16651423757315396782425),(8,31789081718511212039175),(9,16651423757315396782425),(10,7568828980597907628375),(11,7568828980597907628375),(12,215872593746736539229801676800),(13,87301416588753747482640384000),(14,-133211390058523174259400),(15,-105963605728370706797250),(16,75604737674572229246976),(17,-86284732666349588840448),(18,9961472)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row37.Holds x)
    (h1 : row38.Holds x)
    (h2 : row39.Holds x)
    (h3 : row1.Holds x)
    (h4 : row2.Holds x)
    (h5 : row4.Holds x)
    (h6 : row40.Holds x)
    (h7 : row41.Holds x)
    (h8 : row24.Holds x)
    (h9 : row42.Holds x)
    (h10 : row12.Holds x)
    (h11 : row43.Holds x)
    (h12 : row17.Holds x)
    (h13 : row26.Holds x)
    (h14 : row32.Holds x)
    (h15 : row33.Holds x)
    (h16 : row18.Holds x)
    (h17 : row19.Holds x)
    (h18 : row46.Holds x)
    : False := by
  apply positive_constant x one 2056635570546685479073663735 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 2056635570546685479073663735 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
end b15_4

namespace b15_5
private def inputs : Array Row := #[row37,row38,row39,row1,row2,row4,row40,row41,row24,row42,row12,row43,row17,row26,row32,row33,row18,row19,row47]
private def weights : Weights := [(0,104392292629190681346312),(1,12817630453909033562322),(2,181351460288593920),(3,120817229477775372564499005440),(4,279364504868069146036797440000),(5,47618949693420877165363200000),(6,23809474846710438582681600000),(7,16651422075514146449375),(8,31789078507799734130625),(9,16651422075514146449375),(10,7568828216142793840625),(11,7568828216142793840625),(12,215872571943507976482979840000),(13,87301407771271608136499200000),(14,-133211376604113171595000),(15,-105963595025999113768750),(16,75601232237955939041280),(17,-86284723951552980582400),(18,9961472)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row37.Holds x)
    (h1 : row38.Holds x)
    (h2 : row39.Holds x)
    (h3 : row1.Holds x)
    (h4 : row2.Holds x)
    (h5 : row4.Holds x)
    (h6 : row40.Holds x)
    (h7 : row41.Holds x)
    (h8 : row24.Holds x)
    (h9 : row42.Holds x)
    (h10 : row12.Holds x)
    (h11 : row43.Holds x)
    (h12 : row17.Holds x)
    (h13 : row26.Holds x)
    (h14 : row32.Holds x)
    (h15 : row33.Holds x)
    (h16 : row18.Holds x)
    (h17 : row19.Holds x)
    (h18 : row47.Holds x)
    : False := by
  apply positive_constant x one 2057263116822359455831794001 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 2057263116822359455831794001 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
end b15_5

namespace b16_native
private def inputs : Array Row := #[row21,row0,row2,row4,row5,row40,row53,row23,row6,row7,row24,row12,row25,row48,row17,row26,row18,row19,row20]
private def weights : Weights := [(0,419432),(1,1468005),(2,7036867706880),(3,2638825390080),(4,5277650780160),(5,3518433853440),(6,879608463360),(7,1759216926720),(8,2638825390080),(9,209715),(10,2097150),(11,2097150),(12,1677720),(13,2097150),(14,10555301560320),(15,3518433853440),(16,2936010),(17,-2097152),(18,209715)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row21.Holds x)
    (h1 : row0.Holds x)
    (h2 : row2.Holds x)
    (h3 : row4.Holds x)
    (h4 : row5.Holds x)
    (h5 : row40.Holds x)
    (h6 : row53.Holds x)
    (h7 : row23.Holds x)
    (h8 : row6.Holds x)
    (h9 : row7.Holds x)
    (h10 : row24.Holds x)
    (h11 : row12.Holds x)
    (h12 : row25.Holds x)
    (h13 : row48.Holds x)
    (h14 : row17.Holds x)
    (h15 : row26.Holds x)
    (h16 : row18.Holds x)
    (h17 : row19.Holds x)
    (h18 : row20.Holds x)
    : False := by
  apply positive_constant x one 1536022109480 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 1536022109480 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
end b16_native

namespace b17_native
private def inputs : Array Row := #[row21,row0,row2,row4,row5,row40,row53,row23,row6,row7,row24,row12,row25,row48,row17,row26,row18,row19,row20]
private def weights : Weights := [(0,419432),(1,1468005),(2,7036867706880),(3,2638825390080),(4,5277650780160),(5,3518433853440),(6,879608463360),(7,1759216926720),(8,2638825390080),(9,209715),(10,2097150),(11,2097150),(12,1677720),(13,2097150),(14,10555301560320),(15,3518433853440),(16,2936010),(17,-2097152),(18,209715)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row21.Holds x)
    (h1 : row0.Holds x)
    (h2 : row2.Holds x)
    (h3 : row4.Holds x)
    (h4 : row5.Holds x)
    (h5 : row40.Holds x)
    (h6 : row53.Holds x)
    (h7 : row23.Holds x)
    (h8 : row6.Holds x)
    (h9 : row7.Holds x)
    (h10 : row24.Holds x)
    (h11 : row12.Holds x)
    (h12 : row25.Holds x)
    (h13 : row48.Holds x)
    (h14 : row17.Holds x)
    (h15 : row26.Holds x)
    (h16 : row18.Holds x)
    (h17 : row19.Holds x)
    (h18 : row20.Holds x)
    : False := by
  apply positive_constant x one 1536022109480 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 1536022109480 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
end b17_native

namespace b19_0
private def inputs : Array Row := #[row27,row28,row29,row30,row23,row6,row31,row32,row33,row18,row34,row20,row35]
private def weights : Weights := [(0,80),(1,2260),(2,160),(3,335544320),(4,335544320),(5,671088640),(6,335544320),(7,160),(8,160),(9,-160),(10,80),(11,80),(12,1)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row27.Holds x)
    (h1 : row28.Holds x)
    (h2 : row29.Holds x)
    (h3 : row30.Holds x)
    (h4 : row23.Holds x)
    (h5 : row6.Holds x)
    (h6 : row31.Holds x)
    (h7 : row32.Holds x)
    (h8 : row33.Holds x)
    (h9 : row18.Holds x)
    (h10 : row34.Holds x)
    (h11 : row20.Holds x)
    (h12 : row35.Holds x)
    : False := by
  apply positive_constant x one 85815559 (by decide)
  apply checked_nonpos inputs (fun j => j < 13) weights (.node 85815559 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
end b19_0

namespace b19_1
private def inputs : Array Row := #[row27,row28,row29,row30,row23,row6,row31,row32,row33,row18,row34,row20,row36]
private def weights : Weights := [(0,79),(1,2260),(2,160),(3,335544320),(4,335544320),(5,671088640),(6,335544320),(7,160),(8,160),(9,-160),(10,80),(11,80),(12,1)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row27.Holds x)
    (h1 : row28.Holds x)
    (h2 : row29.Holds x)
    (h3 : row30.Holds x)
    (h4 : row23.Holds x)
    (h5 : row6.Holds x)
    (h6 : row31.Holds x)
    (h7 : row32.Holds x)
    (h8 : row33.Holds x)
    (h9 : row18.Holds x)
    (h10 : row34.Holds x)
    (h11 : row20.Holds x)
    (h12 : row36.Holds x)
    : False := by
  apply positive_constant x one 85815560 (by decide)
  apply checked_nonpos inputs (fun j => j < 13) weights (.node 85815560 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
end b19_1

namespace b19_2
private def inputs : Array Row := #[row37,row38,row39,row1,row2,row4,row5,row40,row41,row24,row13,row54,row17,row26,row32,row33,row18,row19,row44]
private def weights : Weights := [(0,3073818295095063827253),(1,401041302212929800018),(2,2468570495713280),(3,3446542542625167971371188224),(4,7619032724282587563278991360),(5,2857137271605970336229621760),(6,952379090535323445409873920),(7,3809516362141293781639495680),(8,363303791250352266468),(9,1180737321563644866021),(10,363303791250352266468),(11,454129739062940333085),(12,4190467998355423159803445248),(13,3047613089713035025311596544),(14,-3178908173440582331595),(15,-2724778434377641998510),(16,1989598360851964755968),(17,-2270650860776109113344),(18,524288)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row37.Holds x)
    (h1 : row38.Holds x)
    (h2 : row39.Holds x)
    (h3 : row1.Holds x)
    (h4 : row2.Holds x)
    (h5 : row4.Holds x)
    (h6 : row5.Holds x)
    (h7 : row40.Holds x)
    (h8 : row41.Holds x)
    (h9 : row24.Holds x)
    (h10 : row13.Holds x)
    (h11 : row54.Holds x)
    (h12 : row17.Holds x)
    (h13 : row26.Holds x)
    (h14 : row32.Holds x)
    (h15 : row33.Holds x)
    (h16 : row18.Holds x)
    (h17 : row19.Holds x)
    (h18 : row44.Holds x)
    : False := by
  apply positive_constant x one 242923213777289438490894122 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 242923213777289438490894122 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
end b19_2

namespace b19_3
private def inputs : Array Row := #[row37,row38,row39,row1,row2,row4,row5,row40,row41,row24,row13,row54,row17,row26,row32,row33,row18,row19,row45]
private def weights : Weights := [(0,768455072118864929103),(1,100260891386147516118),(2,1193101712424960),(3,861683807968355118001160192),(4,1904757988689218395994849280),(5,714284245758456898498068480),(6,238094748586152299499356160),(7,952378994344609197997424640),(8,90825938639126701164),(9,295184300577161778783),(10,90825938639126701164),(11,113532423298908376455),(12,1047616893779070117797167104),(13,761903195475687358397939712),(14,-794726963092358635185),(15,-681194539793450258730),(16,497376528129989279744),(17,-567662657859839066112),(18,131072)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row37.Holds x)
    (h1 : row38.Holds x)
    (h2 : row39.Holds x)
    (h3 : row1.Holds x)
    (h4 : row2.Holds x)
    (h5 : row4.Holds x)
    (h6 : row5.Holds x)
    (h7 : row40.Holds x)
    (h8 : row41.Holds x)
    (h9 : row24.Holds x)
    (h10 : row13.Holds x)
    (h11 : row54.Holds x)
    (h12 : row17.Holds x)
    (h13 : row26.Holds x)
    (h14 : row32.Holds x)
    (h15 : row33.Holds x)
    (h16 : row18.Holds x)
    (h17 : row19.Holds x)
    (h18 : row45.Holds x)
    : False := by
  apply positive_constant x one 60734927270989216951197918 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 60734927270989216951197918 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
end b19_3

namespace b19_4
private def inputs : Array Row := #[row37,row38,row39,row1,row2,row4,row5,row40,row41,row24,row13,row54,row17,row26,row32,row33,row18,row19,row46]
private def weights : Weights := [(0,6147636587116306287205),(1,802082604024823028530),(2,4937140991426560),(3,6893085081803766561528348672),(4,15238065440946108651515412480),(5,5714274540354790744318279680),(6,1904758180118263581439426560),(7,7619032720473054325757706240),(8,726607582137399132324),(9,2361474641946547180053),(10,726607582137399132324),(11,908259477671748915405),(12,8380935992520359758333476864),(13,6095226176378443460606164992),(14,-6357816343702242407835),(15,-5449556866030493492430),(16,3979196719714327855104),(17,-4541301719281557307392),(18,524288)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row37.Holds x)
    (h1 : row38.Holds x)
    (h2 : row39.Holds x)
    (h3 : row1.Holds x)
    (h4 : row2.Holds x)
    (h5 : row4.Holds x)
    (h6 : row5.Holds x)
    (h7 : row40.Holds x)
    (h8 : row41.Holds x)
    (h9 : row24.Holds x)
    (h10 : row13.Holds x)
    (h11 : row54.Holds x)
    (h12 : row17.Holds x)
    (h13 : row26.Holds x)
    (h14 : row32.Holds x)
    (h15 : row33.Holds x)
    (h16 : row18.Holds x)
    (h17 : row19.Holds x)
    (h18 : row46.Holds x)
    : False := by
  apply positive_constant x one 485846427311621956381532554 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 485846427311621956381532554 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
end b19_4

namespace b19_5
private def inputs : Array Row := #[row37,row38,row39,row1,row2,row4,row5,row40,row41,row24,row13,row54,row17,row26,row32,row33,row18,row19,row47]
private def weights : Weights := [(0,6147640573877098065523),(1,802087130688143557438),(2,9544813699399680),(3,6893470460300271562795253760),(4,15238063901894680692916224000),(5,5714273963210505259843584000),(6,1904757987736835086614528000),(7,7619031950947340346458112000),(8,726607508749708208700),(9,2361474403436551678275),(10,726607508749708208700),(11,908259385937135260875),(12,8380935146042074381103923200),(13,6095225560757872277166489600),(14,-6357815701559946826125),(15,-5449556315622811565250),(16,3979012223050312581120),(17,-4541301260608051609600),(18,524288)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row37.Holds x)
    (h1 : row38.Holds x)
    (h2 : row39.Holds x)
    (h3 : row1.Holds x)
    (h4 : row2.Holds x)
    (h5 : row4.Holds x)
    (h6 : row5.Holds x)
    (h7 : row40.Holds x)
    (h8 : row41.Holds x)
    (h9 : row24.Holds x)
    (h10 : row13.Holds x)
    (h11 : row54.Holds x)
    (h12 : row17.Holds x)
    (h13 : row26.Holds x)
    (h14 : row32.Holds x)
    (h15 : row33.Holds x)
    (h16 : row18.Holds x)
    (h17 : row19.Holds x)
    (h18 : row47.Holds x)
    : False := by
  apply positive_constant x one 485879417924956815009327654 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 485879417924956815009327654 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
end b19_5

namespace b21_0
private def inputs : Array Row := #[row27,row28,row29,row30,row23,row6,row31,row32,row33,row18,row34,row20,row35]
private def weights : Weights := [(0,80),(1,2260),(2,160),(3,335544320),(4,335544320),(5,671088640),(6,335544320),(7,160),(8,160),(9,-160),(10,80),(11,80),(12,1)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row27.Holds x)
    (h1 : row28.Holds x)
    (h2 : row29.Holds x)
    (h3 : row30.Holds x)
    (h4 : row23.Holds x)
    (h5 : row6.Holds x)
    (h6 : row31.Holds x)
    (h7 : row32.Holds x)
    (h8 : row33.Holds x)
    (h9 : row18.Holds x)
    (h10 : row34.Holds x)
    (h11 : row20.Holds x)
    (h12 : row35.Holds x)
    : False := by
  apply positive_constant x one 85815559 (by decide)
  apply checked_nonpos inputs (fun j => j < 13) weights (.node 85815559 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
end b21_0

namespace b21_1
private def inputs : Array Row := #[row27,row28,row29,row30,row23,row6,row31,row32,row33,row18,row34,row20,row36]
private def weights : Weights := [(0,79),(1,2260),(2,160),(3,335544320),(4,335544320),(5,671088640),(6,335544320),(7,160),(8,160),(9,-160),(10,80),(11,80),(12,1)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row27.Holds x)
    (h1 : row28.Holds x)
    (h2 : row29.Holds x)
    (h3 : row30.Holds x)
    (h4 : row23.Holds x)
    (h5 : row6.Holds x)
    (h6 : row31.Holds x)
    (h7 : row32.Holds x)
    (h8 : row33.Holds x)
    (h9 : row18.Holds x)
    (h10 : row34.Holds x)
    (h11 : row20.Holds x)
    (h12 : row36.Holds x)
    : False := by
  apply positive_constant x one 85815560 (by decide)
  apply checked_nonpos inputs (fun j => j < 13) weights (.node 85815560 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
end b21_1

namespace b21_2
private def inputs : Array Row := #[row37,row38,row39,row1,row2,row4,row40,row41,row24,row42,row55,row43,row17,row26,row32,row33,row18,row19,row44]
private def weights : Weights := [(0,965133836830260416770152),(1,114532149084787841553522),(2,861531103003934720),(3,1096176889236227396122638811136),(4,2552375962634666833698462105600),(5,547617977057810981110677504000),(6,464284806635970179637313536000),(7,163486706062658519910600),(8,277019140828393603181850),(9,106720488679790978274975),(10,45412973906294033308500),(11,56766217382867541635625),(12,1790472690206408077370562969600),(13,940474351903631902342250496000),(14,-1217067700688680092667800),(15,-976378938985321716132750),(16,694369827937335699832832),(17,-792457150410862080557056),(18,182976512)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row37.Holds x)
    (h1 : row38.Holds x)
    (h2 : row39.Holds x)
    (h3 : row1.Holds x)
    (h4 : row2.Holds x)
    (h5 : row4.Holds x)
    (h6 : row40.Holds x)
    (h7 : row41.Holds x)
    (h8 : row24.Holds x)
    (h9 : row42.Holds x)
    (h10 : row55.Holds x)
    (h11 : row43.Holds x)
    (h12 : row17.Holds x)
    (h13 : row26.Holds x)
    (h14 : row32.Holds x)
    (h15 : row33.Holds x)
    (h16 : row18.Holds x)
    (h17 : row19.Holds x)
    (h18 : row44.Holds x)
    : False := by
  apply positive_constant x one 4687741331107183565954218526 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 4687741331107183565954218526 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
end b21_2

namespace b21_3
private def inputs : Array Row := #[row37,row38,row39,row1,row2,row4,row40,row41,row24,row42,row55,row43,row17,row26,row32,row33,row18,row19,row45]
private def weights : Weights := [(0,241283635847642575037112),(1,28633235389026614043702),(2,416392497636311040),(3,274061037139306878638477017088),(4,638093926210888162658274508800),(5,136904480437037572212129792000),(6,116071189935749246005936128000),(7,40871672387607015523800),(8,69254778212334109637550),(9,26680119475243468466925),(10,11353242329890837645500),(11,14191552912363547056875),(12,447618127341966323058789580800),(13,235118564228825395755614208000),(14,-304266894441074448899400),(15,-244094710092653009378250),(16,173584408317366258630656),(17,-198114267593083834073088),(18,45744128)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row37.Holds x)
    (h1 : row38.Holds x)
    (h2 : row39.Holds x)
    (h3 : row1.Holds x)
    (h4 : row2.Holds x)
    (h5 : row4.Holds x)
    (h6 : row40.Holds x)
    (h7 : row41.Holds x)
    (h8 : row24.Holds x)
    (h9 : row42.Holds x)
    (h10 : row55.Holds x)
    (h11 : row43.Holds x)
    (h12 : row17.Holds x)
    (h13 : row26.Holds x)
    (h14 : row32.Holds x)
    (h15 : row33.Holds x)
    (h16 : row18.Holds x)
    (h17 : row19.Holds x)
    (h18 : row45.Holds x)
    : False := by
  apply positive_constant x one 1173376570627109627221118586 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 1173376570627109627221118586 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
end b21_3

namespace b21_4
private def inputs : Array Row := #[row37,row38,row39,row1,row2,row4,row40,row41,row24,row42,row55,row43,row17,row26,row32,row33,row18,row19,row46]
private def weights : Weights := [(0,1930267672695386401283560),(1,229064298055045297694290),(2,1723062206007869440),(3,2192353777376269008852177911808),(4,5104751922716946398257663180800),(5,1095235953568001559327670272000),(6,928569612807653495951720448000),(7,326973411961829609545800),(8,554038281379766838397050),(9,213440977252860995120175),(10,90825947767174891540500),(11,113532434708968614425625),(12,3580945378622335533106121932800),(13,1880948702866785286671433728000),(14,-2434135400160287093285400),(15,-1952757876994260168120750),(16,1388739655180300421431296),(17,-1584914300029263500279808),(18,182976512)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row37.Holds x)
    (h1 : row38.Holds x)
    (h2 : row39.Holds x)
    (h3 : row1.Holds x)
    (h4 : row2.Holds x)
    (h5 : row4.Holds x)
    (h6 : row40.Holds x)
    (h7 : row41.Holds x)
    (h8 : row24.Holds x)
    (h9 : row42.Holds x)
    (h10 : row55.Holds x)
    (h11 : row43.Holds x)
    (h12 : row17.Holds x)
    (h13 : row26.Holds x)
    (h14 : row32.Holds x)
    (h15 : row33.Holds x)
    (h16 : row18.Holds x)
    (h17 : row19.Holds x)
    (h18 : row46.Holds x)
    : False := by
  apply positive_constant x one 9375482657515216912838805310 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 9375482657515216912838805310 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
end b21_4

namespace b21_5
private def inputs : Array Row := #[row37,row38,row39,row1,row2,row4,row40,row41,row24,row42,row55,row43,row17,row26,row32,row33,row18,row19,row47]
private def weights : Weights := [(0,1930269085816006168040152),(1,229065882997682526936862),(2,3331139981090488320),(3,2192488296018269245714716426240),(4,5104751407134718032126935040000),(5,1095235842948680174803353600000),(6,928569519021707104724582400000),(7,326973378937368693915000),(8,554038225421652509133750),(9,213440955695226786305625),(10,90825938593713526087500),(11,113532423242141907609375),(12,3580945016945249962835312640000),(13,1880948512890124648031846400000),(14,-2434135154311522499145000),(15,-1952757679764840810881250),(16,1388675265844559090810880),(17,-1584914139952210011750400),(18,182976512)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row37.Holds x)
    (h1 : row38.Holds x)
    (h2 : row39.Holds x)
    (h3 : row1.Holds x)
    (h4 : row2.Holds x)
    (h5 : row4.Holds x)
    (h6 : row40.Holds x)
    (h7 : row41.Holds x)
    (h8 : row24.Holds x)
    (h9 : row42.Holds x)
    (h10 : row55.Holds x)
    (h11 : row43.Holds x)
    (h12 : row17.Holds x)
    (h13 : row26.Holds x)
    (h14 : row32.Holds x)
    (h15 : row33.Holds x)
    (h16 : row18.Holds x)
    (h17 : row19.Holds x)
    (h18 : row47.Holds x)
    : False := by
  apply positive_constant x one 9387012560317726798699316946 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 9387012560317726798699316946 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
end b21_5

namespace b22_0
private def inputs : Array Row := #[row27,row28,row29,row30,row23,row6,row31,row32,row33,row18,row34,row20,row35]
private def weights : Weights := [(0,80),(1,2260),(2,160),(3,335544320),(4,335544320),(5,671088640),(6,335544320),(7,160),(8,160),(9,-160),(10,80),(11,80),(12,1)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row27.Holds x)
    (h1 : row28.Holds x)
    (h2 : row29.Holds x)
    (h3 : row30.Holds x)
    (h4 : row23.Holds x)
    (h5 : row6.Holds x)
    (h6 : row31.Holds x)
    (h7 : row32.Holds x)
    (h8 : row33.Holds x)
    (h9 : row18.Holds x)
    (h10 : row34.Holds x)
    (h11 : row20.Holds x)
    (h12 : row35.Holds x)
    : False := by
  apply positive_constant x one 85815559 (by decide)
  apply checked_nonpos inputs (fun j => j < 13) weights (.node 85815559 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
end b22_0

namespace b22_1
private def inputs : Array Row := #[row27,row28,row29,row30,row23,row6,row31,row32,row33,row18,row34,row20,row36]
private def weights : Weights := [(0,79),(1,2260),(2,160),(3,335544320),(4,335544320),(5,671088640),(6,335544320),(7,160),(8,160),(9,-160),(10,80),(11,80),(12,1)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row27.Holds x)
    (h1 : row28.Holds x)
    (h2 : row29.Holds x)
    (h3 : row30.Holds x)
    (h4 : row23.Holds x)
    (h5 : row6.Holds x)
    (h6 : row31.Holds x)
    (h7 : row32.Holds x)
    (h8 : row33.Holds x)
    (h9 : row18.Holds x)
    (h10 : row34.Holds x)
    (h11 : row20.Holds x)
    (h12 : row36.Holds x)
    : False := by
  apply positive_constant x one 85815560 (by decide)
  apply checked_nonpos inputs (fun j => j < 13) weights (.node 85815560 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
end b22_1

namespace b22_2
private def inputs : Array Row := #[row37,row38,row39,row1,row2,row4,row5,row40,row41,row24,row48,row17,row26,row32,row33,row18,row19,row44]
private def weights : Weights := [(0,3527948034158004160338),(1,855171041275870133103),(2,2468570495713280),(3,3446542542625167971371188224),(4,7619032724282587563278991360),(5,2857137271605970336229621760),(6,1904758181070646890819747840),(7,3809516362141293781639495680),(8,454129739062940333085),(9,908259478125880666170),(10,454129739062940333085),(11,5714274543211940672459243520),(12,3809516362141293781639495680),(13,-2724778434377641998510),(14,-2270648695314701665425),(15,1989598360851964755968),(16,-2270650860776109113344),(17,524288)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row37.Holds x)
    (h1 : row38.Holds x)
    (h2 : row39.Holds x)
    (h3 : row1.Holds x)
    (h4 : row2.Holds x)
    (h5 : row4.Holds x)
    (h6 : row5.Holds x)
    (h7 : row40.Holds x)
    (h8 : row41.Holds x)
    (h9 : row24.Holds x)
    (h10 : row48.Holds x)
    (h11 : row17.Holds x)
    (h12 : row26.Holds x)
    (h13 : row32.Holds x)
    (h14 : row33.Holds x)
    (h15 : row18.Holds x)
    (h16 : row19.Holds x)
    (h17 : row44.Holds x)
    : False := by
  apply positive_constant x one 338169297166124915957877044 (by decide)
  apply checked_nonpos inputs (fun j => j < 18) weights (.node 338169297166124915957877044 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
end b22_2

namespace b22_3
private def inputs : Array Row := #[row37,row38,row39,row1,row2,row4,row5,row40,row41,row24,row48,row17,row26,row32,row33,row18,row19,row45]
private def weights : Weights := [(0,881987495417773305558),(1,213793314685055892573),(2,1193101712424960),(3,861683807968355118001160192),(4,1904757988689218395994849280),(5,714284245758456898498068480),(6,476189497172304598998712320),(7,952378994344609197997424640),(8,113532423298908376455),(9,227064846597816752910),(10,113532423298908376455),(11,1428568491516913796996136960),(12,952378994344609197997424640),(13,-681194539793450258730),(14,-567662116494541882275),(15,497376528129989279744),(16,-567662657859839066112),(17,131072)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row37.Holds x)
    (h1 : row38.Holds x)
    (h2 : row39.Holds x)
    (h3 : row1.Holds x)
    (h4 : row2.Holds x)
    (h5 : row4.Holds x)
    (h6 : row5.Holds x)
    (h7 : row40.Holds x)
    (h8 : row41.Holds x)
    (h9 : row24.Holds x)
    (h10 : row48.Holds x)
    (h11 : row17.Holds x)
    (h12 : row26.Holds x)
    (h13 : row32.Holds x)
    (h14 : row33.Holds x)
    (h15 : row18.Holds x)
    (h16 : row19.Holds x)
    (h17 : row45.Holds x)
    : False := by
  apply positive_constant x one 84546445713223827251909724 (by decide)
  apply checked_nonpos inputs (fun j => j < 18) weights (.node 84546445713223827251909724 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
end b22_3

namespace b22_4
private def inputs : Array Row := #[row37,row38,row39,row1,row2,row4,row5,row40,row41,row24,row48,row17,row26,row32,row33,row18,row19,row46]
private def weights : Weights := [(0,7055896064788055202610),(1,1710342081696571943935),(2,4937140991426560),(3,6893085081803766561528348672),(4,15238065440946108651515412480),(5,5714274540354790744318279680),(6,3809516360236527162878853120),(7,7619032720473054325757706240),(8,908259477671748915405),(9,1816518955343497830810),(10,908259477671748915405),(11,11428549080709581488636559360),(12,7619032720473054325757706240),(13,-5449556866030493492430),(14,-4541297388358744577025),(15,3979196719714327855104),(16,-4541301719281557307392),(17,524288)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row37.Holds x)
    (h1 : row38.Holds x)
    (h2 : row39.Holds x)
    (h3 : row1.Holds x)
    (h4 : row2.Holds x)
    (h5 : row4.Holds x)
    (h6 : row5.Holds x)
    (h7 : row40.Holds x)
    (h8 : row41.Holds x)
    (h9 : row24.Holds x)
    (h10 : row48.Holds x)
    (h11 : row17.Holds x)
    (h12 : row26.Holds x)
    (h13 : row32.Holds x)
    (h14 : row33.Holds x)
    (h15 : row18.Holds x)
    (h16 : row19.Holds x)
    (h17 : row46.Holds x)
    : False := by
  apply positive_constant x one 676338593994046406005952500 (by decide)
  apply checked_nonpos inputs (fun j => j < 18) weights (.node 676338593994046406005952500 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
end b22_4

namespace b22_5
private def inputs : Array Row := #[row37,row38,row39,row1,row2,row4,row5,row40,row41,row24,row48,row17,row26,row32,row33,row18,row19,row47]
private def weights : Weights := [(0,7055899959814233326398),(1,1710346516625278818313),(2,9544813699399680),(3,6893470460300271562795253760),(4,15238063901894680692916224000),(5,5714273963210505259843584000),(6,3809515975473670173229056000),(7,7619031950947340346458112000),(8,908259385937135260875),(9,1816518771874270521750),(10,908259385937135260875),(11,11428547926421010519687168000),(12,7619031950947340346458112000),(13,-5449556315622811565250),(14,-4541296929685676304375),(15,3979012223050312581120),(16,-4541301260608051609600),(17,524288)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row37.Holds x)
    (h1 : row38.Holds x)
    (h2 : row39.Holds x)
    (h3 : row1.Holds x)
    (h4 : row2.Holds x)
    (h5 : row4.Holds x)
    (h6 : row5.Holds x)
    (h7 : row40.Holds x)
    (h8 : row41.Holds x)
    (h9 : row24.Holds x)
    (h10 : row48.Holds x)
    (h11 : row17.Holds x)
    (h12 : row26.Holds x)
    (h13 : row32.Holds x)
    (h14 : row33.Holds x)
    (h15 : row18.Holds x)
    (h16 : row19.Holds x)
    (h17 : row47.Holds x)
    : False := by
  apply positive_constant x one 676371565367587192105476204 (by decide)
  apply checked_nonpos inputs (fun j => j < 18) weights (.node 676371565367587192105476204 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
end b22_5

namespace b23_0
private def inputs : Array Row := #[row27,row28,row29,row30,row23,row6,row31,row32,row33,row18,row34,row20,row35]
private def weights : Weights := [(0,80),(1,2260),(2,160),(3,335544320),(4,335544320),(5,671088640),(6,335544320),(7,160),(8,160),(9,-160),(10,80),(11,80),(12,1)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row27.Holds x)
    (h1 : row28.Holds x)
    (h2 : row29.Holds x)
    (h3 : row30.Holds x)
    (h4 : row23.Holds x)
    (h5 : row6.Holds x)
    (h6 : row31.Holds x)
    (h7 : row32.Holds x)
    (h8 : row33.Holds x)
    (h9 : row18.Holds x)
    (h10 : row34.Holds x)
    (h11 : row20.Holds x)
    (h12 : row35.Holds x)
    : False := by
  apply positive_constant x one 85815559 (by decide)
  apply checked_nonpos inputs (fun j => j < 13) weights (.node 85815559 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
end b23_0

namespace b23_1
private def inputs : Array Row := #[row27,row28,row29,row30,row23,row6,row31,row32,row33,row18,row34,row20,row36]
private def weights : Weights := [(0,79),(1,2260),(2,160),(3,335544320),(4,335544320),(5,671088640),(6,335544320),(7,160),(8,160),(9,-160),(10,80),(11,80),(12,1)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row27.Holds x)
    (h1 : row28.Holds x)
    (h2 : row29.Holds x)
    (h3 : row30.Holds x)
    (h4 : row23.Holds x)
    (h5 : row6.Holds x)
    (h6 : row31.Holds x)
    (h7 : row32.Holds x)
    (h8 : row33.Holds x)
    (h9 : row18.Holds x)
    (h10 : row34.Holds x)
    (h11 : row20.Holds x)
    (h12 : row36.Holds x)
    : False := by
  apply positive_constant x one 85815560 (by decide)
  apply checked_nonpos inputs (fun j => j < 13) weights (.node 85815560 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
end b23_1

namespace b23_2
private def inputs : Array Row := #[row37,row38,row39,row1,row2,row4,row5,row40,row41,row24,row48,row17,row26,row32,row33,row18,row19,row44]
private def weights : Weights := [(0,3527948034158004160338),(1,855171041275870133103),(2,2468570495713280),(3,3446542542625167971371188224),(4,7619032724282587563278991360),(5,2857137271605970336229621760),(6,1904758181070646890819747840),(7,3809516362141293781639495680),(8,454129739062940333085),(9,908259478125880666170),(10,454129739062940333085),(11,5714274543211940672459243520),(12,3809516362141293781639495680),(13,-2724778434377641998510),(14,-2270648695314701665425),(15,1989598360851964755968),(16,-2270650860776109113344),(17,524288)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row37.Holds x)
    (h1 : row38.Holds x)
    (h2 : row39.Holds x)
    (h3 : row1.Holds x)
    (h4 : row2.Holds x)
    (h5 : row4.Holds x)
    (h6 : row5.Holds x)
    (h7 : row40.Holds x)
    (h8 : row41.Holds x)
    (h9 : row24.Holds x)
    (h10 : row48.Holds x)
    (h11 : row17.Holds x)
    (h12 : row26.Holds x)
    (h13 : row32.Holds x)
    (h14 : row33.Holds x)
    (h15 : row18.Holds x)
    (h16 : row19.Holds x)
    (h17 : row44.Holds x)
    : False := by
  apply positive_constant x one 338169297166124915957877044 (by decide)
  apply checked_nonpos inputs (fun j => j < 18) weights (.node 338169297166124915957877044 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
end b23_2

namespace b23_3
private def inputs : Array Row := #[row37,row38,row39,row1,row2,row4,row5,row40,row41,row24,row48,row17,row26,row32,row33,row18,row19,row45]
private def weights : Weights := [(0,881987495417773305558),(1,213793314685055892573),(2,1193101712424960),(3,861683807968355118001160192),(4,1904757988689218395994849280),(5,714284245758456898498068480),(6,476189497172304598998712320),(7,952378994344609197997424640),(8,113532423298908376455),(9,227064846597816752910),(10,113532423298908376455),(11,1428568491516913796996136960),(12,952378994344609197997424640),(13,-681194539793450258730),(14,-567662116494541882275),(15,497376528129989279744),(16,-567662657859839066112),(17,131072)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row37.Holds x)
    (h1 : row38.Holds x)
    (h2 : row39.Holds x)
    (h3 : row1.Holds x)
    (h4 : row2.Holds x)
    (h5 : row4.Holds x)
    (h6 : row5.Holds x)
    (h7 : row40.Holds x)
    (h8 : row41.Holds x)
    (h9 : row24.Holds x)
    (h10 : row48.Holds x)
    (h11 : row17.Holds x)
    (h12 : row26.Holds x)
    (h13 : row32.Holds x)
    (h14 : row33.Holds x)
    (h15 : row18.Holds x)
    (h16 : row19.Holds x)
    (h17 : row45.Holds x)
    : False := by
  apply positive_constant x one 84546445713223827251909724 (by decide)
  apply checked_nonpos inputs (fun j => j < 18) weights (.node 84546445713223827251909724 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
end b23_3

namespace b23_4
private def inputs : Array Row := #[row37,row38,row39,row1,row2,row4,row5,row40,row41,row24,row48,row17,row26,row32,row33,row18,row19,row46]
private def weights : Weights := [(0,7055896064788055202610),(1,1710342081696571943935),(2,4937140991426560),(3,6893085081803766561528348672),(4,15238065440946108651515412480),(5,5714274540354790744318279680),(6,3809516360236527162878853120),(7,7619032720473054325757706240),(8,908259477671748915405),(9,1816518955343497830810),(10,908259477671748915405),(11,11428549080709581488636559360),(12,7619032720473054325757706240),(13,-5449556866030493492430),(14,-4541297388358744577025),(15,3979196719714327855104),(16,-4541301719281557307392),(17,524288)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row37.Holds x)
    (h1 : row38.Holds x)
    (h2 : row39.Holds x)
    (h3 : row1.Holds x)
    (h4 : row2.Holds x)
    (h5 : row4.Holds x)
    (h6 : row5.Holds x)
    (h7 : row40.Holds x)
    (h8 : row41.Holds x)
    (h9 : row24.Holds x)
    (h10 : row48.Holds x)
    (h11 : row17.Holds x)
    (h12 : row26.Holds x)
    (h13 : row32.Holds x)
    (h14 : row33.Holds x)
    (h15 : row18.Holds x)
    (h16 : row19.Holds x)
    (h17 : row46.Holds x)
    : False := by
  apply positive_constant x one 676338593994046406005952500 (by decide)
  apply checked_nonpos inputs (fun j => j < 18) weights (.node 676338593994046406005952500 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
end b23_4

namespace b23_5
private def inputs : Array Row := #[row37,row38,row39,row1,row2,row4,row5,row40,row41,row24,row48,row17,row26,row32,row33,row18,row19,row47]
private def weights : Weights := [(0,7055899959814233326398),(1,1710346516625278818313),(2,9544813699399680),(3,6893470460300271562795253760),(4,15238063901894680692916224000),(5,5714273963210505259843584000),(6,3809515975473670173229056000),(7,7619031950947340346458112000),(8,908259385937135260875),(9,1816518771874270521750),(10,908259385937135260875),(11,11428547926421010519687168000),(12,7619031950947340346458112000),(13,-5449556315622811565250),(14,-4541296929685676304375),(15,3979012223050312581120),(16,-4541301260608051609600),(17,524288)]
theorem impossible (x : ℕ → ℚ) (one : x 0 = 1)
    (h0 : row37.Holds x)
    (h1 : row38.Holds x)
    (h2 : row39.Holds x)
    (h3 : row1.Holds x)
    (h4 : row2.Holds x)
    (h5 : row4.Holds x)
    (h6 : row5.Holds x)
    (h7 : row40.Holds x)
    (h8 : row41.Holds x)
    (h9 : row24.Holds x)
    (h10 : row48.Holds x)
    (h11 : row17.Holds x)
    (h12 : row26.Holds x)
    (h13 : row32.Holds x)
    (h14 : row33.Holds x)
    (h15 : row18.Holds x)
    (h16 : row19.Holds x)
    (h17 : row47.Holds x)
    : False := by
  apply positive_constant x one 676371565367587192105476204 (by decide)
  apply checked_nonpos inputs (fun j => j < 18) weights (.node 676371565367587192105476204 .zero .zero) x ?_ (by decide +kernel)
  intro j hj
  simp only [decide_eq_true_eq] at hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
end b23_5

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle
