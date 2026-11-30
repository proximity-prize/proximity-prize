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

def row7 : Row := ⟨(.node 1482349 (.node 0 (.node 0 .zero (.node (-2097152) .zero .zero)) (.node 0 .zero (.node (-2097152) .zero .zero))) (.node 0 (.node 0 .zero (.node (-2097152) .zero .zero)) (.node 0 .zero (.node (-2097152) .zero .zero)))), .le⟩
theorem holds7 (x : ℕ → ℚ) (one : x 0=1) (h : (((0 : ℚ) + ((-(2097152 : ℚ)) * (x 11)) + ((-(2097152 : ℚ)) * (x 12)) + ((-(2097152 : ℚ)) * (x 13)) + ((-(2097152 : ℚ)) * (x 14))) ≤ (-(1482349 : ℚ)))) : row7.Holds x := by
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

def row21 : Row := ⟨(.node (-5538540) (.node 1 .zero .zero) .zero), .le⟩
theorem holds21 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 1) ≤ (5538540 : ℚ))) : row21.Holds x := by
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

def row29 : Row := ⟨(.node (-29999) (.node 0 .zero (.node 1 .zero .zero)) (.node 0 (.node 3 .zero .zero) .zero)), .le⟩
theorem holds29 (x : ℕ → ℚ) (one : x 0=1) (h : (((x 5) + ((3 : ℚ) * (x 4))) ≤ (29999 : ℚ))) : row29.Holds x := by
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

def row35 : Row := ⟨(.node 356161991 (.node 0 (.node (-214) .zero .zero) (.node (-214) .zero .zero)) (.node (-214) (.node 938 .zero .zero) .zero)), .lt⟩
theorem holds35 (x : ℕ → ℚ) (one : x 0=1) (h : (((356161991 : ℚ) + ((-(214 : ℚ)) * (x 2)) + ((-(214 : ℚ)) * (x 3)) + ((938 : ℚ) * (x 4)) + ((-(214 : ℚ)) * (x 5))) < (0 : ℚ))) : row35.Holds x := by
  norm_num [row35, Row.Holds, Form.eval, one]
  linarith only [h]

def row36 : Row := ⟨(.node 361404866 (.node (-1) (.node (-214) .zero .zero) (.node (-214) .zero .zero)) (.node (-214) (.node 938 .zero .zero) .zero)), .lt⟩
theorem holds36 (x : ℕ → ℚ) (one : x 0=1) (h : (((361404866 : ℚ) + ((-(1 : ℚ)) * (x 1)) + ((-(214 : ℚ)) * (x 2)) + ((-(214 : ℚ)) * (x 3)) + ((938 : ℚ) * (x 4)) + ((-(214 : ℚ)) * (x 5))) < (0 : ℚ))) : row36.Holds x := by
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

def row44 : Row := ⟨(.node (-978644384432373122594) (.node 177531383717975 (.node 243873668698644 .zero .zero) (.node 3114141268 .zero .zero)) (.node 487866514646810 (.node (-167009307299242) .zero .zero) .zero)), .le⟩
theorem holds44 (x : ℕ → ℚ) (one : x 0=1) (h : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * (x 1)) + ((487866514646810 : ℚ) * (x 2)) + ((243873668698644 : ℚ) * (x 3)) + ((-(167009307299242 : ℚ)) * (x 4)) + ((3114141268 : ℚ) * (x 5))) ≤ (0 : ℚ))) : row44.Holds x := by
  norm_num [row44, Row.Holds, Form.eval, one]
  linarith only [h]

def row45 : Row := ⟨(.node (-244658530062681084636) (.node 44382788527583 (.node 60969174331867 .zero .zero) (.node 1614543223 .zero .zero)) (.node 121967306928667 (.node (-41737228304258) .zero .zero) .zero)), .le⟩
theorem holds45 (x : ℕ → ℚ) (one : x 0=1) (h : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * (x 1)) + ((487869227714668 : ℚ) * (x 2)) + ((243876697327468 : ℚ) * (x 3)) + ((-(166948913217032 : ℚ)) * (x 4)) + ((6458172892 : ℚ) * (x 5))) ≤ (0 : ℚ))) : row45.Holds x := by
  norm_num [row45, Row.Holds, Form.eval, one]
  linarith only [h]

def row46 : Row := ⟨(.node (-1957288756333226740818) (.node 355062765162607 (.node 487747334274488 .zero .zero) (.node 6228282536 .zero .zero)) (.node 975733023046454 (.node (-334018612459906) .zero .zero) .zero)), .le⟩
theorem holds46 (x : ℕ → ℚ) (one : x 0=1) (h : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * (x 1)) + ((975733023046454 : ℚ) * (x 2)) + ((487747334274488 : ℚ) * (x 3)) + ((-(334018612459906 : ℚ)) * (x 4)) + ((6228282536 : ℚ) * (x 5))) ≤ (0 : ℚ))) : row46.Holds x := by
  norm_num [row46, Row.Holds, Form.eval, one]
  linarith only [h]

def row47 : Row := ⟨(.node (-1957268227969929172718) (.node 355062305947321 (.node 487753391532136 .zero .zero) (.node 12916345784 .zero .zero)) (.node 975738449182170 (.node (-333897824295486) .zero .zero) .zero)), .le⟩
theorem holds47 (x : ℕ → ℚ) (one : x 0=1) (h : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * (x 1)) + ((975738449182170 : ℚ) * (x 2)) + ((487753391532136 : ℚ) * (x 3)) + ((-(333897824295486 : ℚ)) * (x 4)) + ((12916345784 : ℚ) * (x 5))) ≤ (0 : ℚ))) : row47.Holds x := by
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
  apply positive_constant x one 34806664671678 (by decide)
  apply checked_nonpos inputs (fun j => j < 21) weights (.node 34806664671678 .zero .zero) x ?_ (by decide +kernel)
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
  apply positive_constant x one 2457420312990 (by decide)
  apply checked_nonpos inputs (fun j => j < 21) weights (.node 2457420312990 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,107),(1,1366),(2,214),(3,448790528),(4,448790528),(5,897581056),(6,448790528),(7,214),(8,214),(9,-214),(10,107),(11,107),(12,1)]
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
  apply positive_constant x one 188816987 (by decide)
  apply checked_nonpos inputs (fun j => j < 13) weights (.node 188816987 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,106),(1,1366),(2,214),(3,448790528),(4,448790528),(5,897581056),(6,448790528),(7,214),(8,214),(9,-214),(10,107),(11,107),(12,1)]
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
  apply positive_constant x one 188816988 (by decide)
  apply checked_nonpos inputs (fun j => j < 13) weights (.node 188816988 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,4259191444109356763640),(1,515065461975872456686),(2,62042862090452992),(3,4473704897309843729263099904),(4,11451594559558450979799040000),(5,1951976345379281417011200000),(6,975988172689640708505600000),(7,682568225834277330625),(8,1303084794774529449375),(9,682568225834277330625),(10,310258284470126059375),(11,310258284470126059375),(12,8848959432386075757117440000),(13,3578623299862015931187200000),(14,-5460545806674218645000),(15,-4343615982581764831250),(16,3327317076801589608448),(17,-3536947816055727718400),(18,19922944)]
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
  apply positive_constant x one 87302733944251292090202639 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 87302733944251292090202639 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,1064813139681541205048),(1,128782854732782291198),(2,32166454217408512),(3,1119053359597551794358583296),(4,2862894937201135437689651200),(5,487993455204738995060736000),(6,243996727602369497530368000),(7,170641835761137928825),(8,325770777362172409575),(9,170641835761137928825),(10,77564470800517240375),(11,77564470800517240375),(12,2212236996928150110942003200),(13,894654667875354824278016000),(14,-1365134686089103430600),(15,-1085902591207241365250),(16,831528462220947095552),(17,-884235810398878564352),(18,19922944)]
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
  apply positive_constant x one 21870474242245562472543191 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 21870474242245562472543191 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,8518382833680713813176),(1,1030130917357690235422),(2,124085724180905984),(3,8947409737331432004803100672),(4,22903188972475774145449164800),(5,3903952665762916047519744000),(6,1951976332881458023759872000),(7,1365136442928062328425),(8,2606169572862664445175),(9,1365136442928062328425),(10,620516564967301058375),(11,620516564967301058375),(12,17697918751458552748756172800),(13,7157246553898679420452864000),(14,-10921091543424498627400),(15,-8687231909542214817250),(16,6654634110996409483264),(17,-7073895586819770155008),(18,19922944)]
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
  apply positive_constant x one 174605466764239512626954983 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 174605466764239512626954983 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,8518505062914329926280),(1,1030262831268203651634),(2,257331633739268096),(3,8952426819492158901145567232),(4,22903159350967955687368294400),(5,3903947616642265173983232000),(6,1951973808321132586991616000),(7,1365134677348611097775),(8,2606166202210984823025),(9,1365134677348611097775),(10,620515762431186862625),(11,620515762431186862625),(12,17697895862111602122057318400),(13,7157237297177486152302592000),(14,-10921077418788888782200),(15,-8687220674036616076750),(16,6652227655160807030784),(17,-7073886437899343233024),(18,19922944)]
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
  apply positive_constant x one 174963792813701428226895233 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 174963792813701428226895233 .zero .zero) x ?_ (by decide +kernel)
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
  apply positive_constant x one 8262347107530 (by decide)
  apply checked_nonpos inputs (fun j => j < 20) weights (.node 8262347107530 .zero .zero) x ?_ (by decide +kernel)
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
  apply positive_constant x one 8262347107530 (by decide)
  apply checked_nonpos inputs (fun j => j < 20) weights (.node 8262347107530 .zero .zero) x ?_ (by decide +kernel)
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
  apply positive_constant x one 2457105740490 (by decide)
  apply checked_nonpos inputs (fun j => j < 22) weights (.node 2457105740490 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,107),(1,1366),(2,214),(3,448790528),(4,448790528),(5,897581056),(6,448790528),(7,214),(8,214),(9,-214),(10,107),(11,107),(12,1)]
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
  apply positive_constant x one 188816987 (by decide)
  apply checked_nonpos inputs (fun j => j < 13) weights (.node 188816987 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,106),(1,1366),(2,214),(3,448790528),(4,448790528),(5,897581056),(6,448790528),(7,214),(8,214),(9,-214),(10,107),(11,107),(12,1)]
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
  apply positive_constant x one 188816988 (by decide)
  apply checked_nonpos inputs (fun j => j < 13) weights (.node 188816988 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,4259191444109356763640),(1,515065461975872456686),(2,62042862090452992),(3,4473704897309843729263099904),(4,11451594559558450979799040000),(5,1951976345379281417011200000),(6,975988172689640708505600000),(7,682568225834277330625),(8,1613343079244655508750),(9,682568225834277330625),(10,1241033137880504237500),(11,310258284470126059375),(12,310258284470126059375),(13,8848959432386075757117440000),(14,3578623299862015931187200000),(15,-5460545806674218645000),(16,-4343615982581764831250),(17,3327317076801589608448),(18,-3536947816055727718400),(19,19922944)]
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
  apply positive_constant x one 87279464572916032635749514 (by decide)
  apply checked_nonpos inputs (fun j => j < 20) weights (.node 87279464572916032635749514 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,1064813139681541205048),(1,128782854732782291198),(2,32166454217408512),(3,1119053359597551794358583296),(4,2862894937201135437689651200),(5,487993455204738995060736000),(6,243996727602369497530368000),(7,170641835761137928825),(8,403335248162689649950),(9,170641835761137928825),(10,310257883202068961500),(11,77564470800517240375),(12,77564470800517240375),(13,2212236996928150110942003200),(14,894654667875354824278016000),(15,-1365134686089103430600),(16,-1085902591207241365250),(17,831528462220947095552),(18,-884235810398878564352),(19,19922944)]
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
  apply positive_constant x one 21864656906935523679515066 (by decide)
  apply checked_nonpos inputs (fun j => j < 20) weights (.node 21864656906935523679515066 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,8518382833680713813176),(1,1030130917357690235422),(2,124085724180905984),(3,8947409737331432004803100672),(4,22903188972475774145449164800),(5,3903952665762916047519744000),(6,1951976332881458023759872000),(7,1365136442928062328425),(8,3226686137829965503550),(9,1365136442928062328425),(10,2482066259869204233500),(11,620516564967301058375),(12,620516564967301058375),(13,17697918751458552748756172800),(14,7157246553898679420452864000),(15,-10921091543424498627400),(16,-8687231909542214817250),(17,6654634110996409483264),(18,-7073895586819770155008),(19,19922944)]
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
  apply positive_constant x one 174558928021866965047576858 (by decide)
  apply checked_nonpos inputs (fun j => j < 20) weights (.node 174558928021866965047576858 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,8518505062914329926280),(1,1030262831268203651634),(2,257331633739268096),(3,8952426819492158901145567232),(4,22903159350967955687368294400),(5,3903947616642265173983232000),(6,1951973808321132586991616000),(7,1365134677348611097775),(8,3226681964642171685650),(9,1365134677348611097775),(10,2482063049724747450500),(11,620515762431186862625),(12,620515762431186862625),(13,17697895862111602122057318400),(14,7157237297177486152302592000),(15,-10921077418788888782200),(16,-8687220674036616076750),(17,6652227655160807030784),(18,-7073886437899343233024),(19,19922944)]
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
  apply positive_constant x one 174917254131519089212198358 (by decide)
  apply checked_nonpos inputs (fun j => j < 20) weights (.node 174917254131519089212198358 .zero .zero) x ?_ (by decide +kernel)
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
  apply positive_constant x one 8261717962530 (by decide)
  apply checked_nonpos inputs (fun j => j < 21) weights (.node 8261717962530 .zero .zero) x ?_ (by decide +kernel)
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
  apply positive_constant x one 8261717962530 (by decide)
  apply checked_nonpos inputs (fun j => j < 21) weights (.node 8261717962530 .zero .zero) x ?_ (by decide +kernel)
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
  apply positive_constant x one 952812377145 (by decide)
  apply checked_nonpos inputs (fun j => j < 16) weights (.node 952812377145 .zero .zero) x ?_ (by decide +kernel)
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
  apply positive_constant x one 332840182320 (by decide)
  apply checked_nonpos inputs (fun j => j < 18) weights (.node 332840182320 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,107),(1,1366),(2,214),(3,448790528),(4,448790528),(5,897581056),(6,448790528),(7,214),(8,214),(9,-214),(10,107),(11,107),(12,1)]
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
  apply positive_constant x one 188816987 (by decide)
  apply checked_nonpos inputs (fun j => j < 13) weights (.node 188816987 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,106),(1,1366),(2,214),(3,448790528),(4,448790528),(5,897581056),(6,448790528),(7,214),(8,214),(9,-214),(10,107),(11,107),(12,1)]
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
  apply positive_constant x one 188816988 (by decide)
  apply checked_nonpos inputs (fun j => j < 13) weights (.node 188816988 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,4259191444109356763640),(1,515065461975872456686),(2,62042862090452992),(3,4473704897309843729263099904),(4,11451594559558450979799040000),(5,1951976345379281417011200000),(6,975988172689640708505600000),(7,682568225834277330625),(8,1303084794774529449375),(9,682568225834277330625),(10,310258284470126059375),(11,310258284470126059375),(12,8848959432386075757117440000),(13,3578623299862015931187200000),(14,-5460545806674218645000),(15,-4343615982581764831250),(16,3327317076801589608448),(17,-3536947816055727718400),(18,19922944)]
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
  apply positive_constant x one 87302733944251292090202639 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 87302733944251292090202639 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,1064813139681541205048),(1,128782854732782291198),(2,32166454217408512),(3,1119053359597551794358583296),(4,2862894937201135437689651200),(5,487993455204738995060736000),(6,243996727602369497530368000),(7,170641835761137928825),(8,325770777362172409575),(9,170641835761137928825),(10,77564470800517240375),(11,77564470800517240375),(12,2212236996928150110942003200),(13,894654667875354824278016000),(14,-1365134686089103430600),(15,-1085902591207241365250),(16,831528462220947095552),(17,-884235810398878564352),(18,19922944)]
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
  apply positive_constant x one 21870474242245562472543191 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 21870474242245562472543191 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,8518382833680713813176),(1,1030130917357690235422),(2,124085724180905984),(3,8947409737331432004803100672),(4,22903188972475774145449164800),(5,3903952665762916047519744000),(6,1951976332881458023759872000),(7,1365136442928062328425),(8,2606169572862664445175),(9,1365136442928062328425),(10,620516564967301058375),(11,620516564967301058375),(12,17697918751458552748756172800),(13,7157246553898679420452864000),(14,-10921091543424498627400),(15,-8687231909542214817250),(16,6654634110996409483264),(17,-7073895586819770155008),(18,19922944)]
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
  apply positive_constant x one 174605466764239512626954983 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 174605466764239512626954983 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,8518505062914329926280),(1,1030262831268203651634),(2,257331633739268096),(3,8952426819492158901145567232),(4,22903159350967955687368294400),(5,3903947616642265173983232000),(6,1951973808321132586991616000),(7,1365134677348611097775),(8,2606166202210984823025),(9,1365134677348611097775),(10,620515762431186862625),(11,620515762431186862625),(12,17697895862111602122057318400),(13,7157237297177486152302592000),(14,-10921077418788888782200),(15,-8687220674036616076750),(16,6652227655160807030784),(17,-7073886437899343233024),(18,19922944)]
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
  apply positive_constant x one 174963792813701428226895233 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 174963792813701428226895233 .zero .zero) x ?_ (by decide +kernel)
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
  apply positive_constant x one 1536877750680 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 1536877750680 .zero .zero) x ?_ (by decide +kernel)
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
  apply positive_constant x one 1536877750680 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 1536877750680 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,107),(1,1366),(2,214),(3,448790528),(4,448790528),(5,897581056),(6,448790528),(7,214),(8,214),(9,-214),(10,107),(11,107),(12,1)]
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
  apply positive_constant x one 188816987 (by decide)
  apply checked_nonpos inputs (fun j => j < 13) weights (.node 188816987 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,106),(1,1366),(2,214),(3,448790528),(4,448790528),(5,897581056),(6,448790528),(7,214),(8,214),(9,-214),(10,107),(11,107),(12,1)]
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
  apply positive_constant x one 188816988 (by decide)
  apply checked_nonpos inputs (fun j => j < 13) weights (.node 188816988 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,250948159507387552685),(1,32334111210858568194),(2,3265413794234368),(3,257375079876706513941692416),(4,624632430521370053443584000),(5,234237161445513770041344000),(6,78079053815171256680448000),(7,312316215260685026721792000),(8,29784795309132101700),(9,96800584754679330525),(10,29784795309132101700),(11,37230994136415127125),(12,343547836786753529393971200),(13,249852972208548021377433600),(14,-260616958954905889875),(15,-223385964818490762750),(16,175121951410609979392),(17,-186155148213459353600),(18,1048576)]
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
  apply positive_constant x one 20073403055192119740961306 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 20073403055192119740961306 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,62737835357599446277),(1,8084393967839358322),(2,1692971274600448),(3,64376770002169970875695104),(4,156157905665516478419435520),(5,58559214624568679407288320),(6,19519738208189559802429440),(7,78078952832758239209717760),(8,7446189196849655076),(9,24200114889761378997),(10,7446189196849655076),(11,9307736496062068845),(12,85886848116034063130689536),(13,62463162266206591367774208),(14,-65154155472434481915),(15,-55846418976372413070),(16,43764655906365636608),(17,-46538726863098871808),(18,1048576)]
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
  apply positive_constant x one 5020703167287527507906250 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 5020703167287527507906250 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,501896315801425660469),(1,64668222007748767058),(2,6530827588468736),(3,514750156457588812014419968),(4,1249264853044133135206318080),(5,468474319891549925702369280),(6,156158106630516641900789760),(7,624632426522066567603159040),(8,59569590236860901604),(9,193601168269797930213),(10,59569590236860901604),(11,74461987796076127005),(12,687095669174273224363474944),(13,499705941217653254082527232),(14,-521233914572532889035),(15,-446771926776456762030),(16,350243900578758393856),(17,-372310294043145797632),(18,1048576)]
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
  apply positive_constant x one 40146805853005344552701226 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 40146805853005344552701226 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,501902679647446125315),(1,64675151328746497246),(2,13543770196803584),(3,515014156721535551136595968),(4,1249263237325524855674634240),(5,468473713997071820877987840),(6,156157904665690606959329280),(7,624631618662762427837317120),(8,59569513193393938812),(9,193600917878530301139),(10,59569513193393938812),(11,74461891491742423515),(12,687094780529038670621048832),(13,499705294930209942269853696),(14,-521233240442196964605),(15,-446771348950454541090),(16,350117245008463527936),(17,-372309812521018064896),(18,1048576)]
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
  apply positive_constant x one 40165625080921325134028614 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 40165625080921325134028614 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,107),(1,1366),(2,214),(3,448790528),(4,448790528),(5,897581056),(6,448790528),(7,214),(8,214),(9,-214),(10,107),(11,107),(12,1)]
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
  apply positive_constant x one 188816987 (by decide)
  apply checked_nonpos inputs (fun j => j < 13) weights (.node 188816987 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,106),(1,1366),(2,214),(3,448790528),(4,448790528),(5,897581056),(6,448790528),(7,214),(8,214),(9,-214),(10,107),(11,107),(12,1)]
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
  apply positive_constant x one 188816988 (by decide)
  apply checked_nonpos inputs (fun j => j < 13) weights (.node 188816988 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,78757162057747870758440),(1,9199669140950393180706),(2,1139629414187794432),(3,81079048849671392617440477184),(4,209251864224658967903600640000),(5,44895455943723472591257600000),(6,38063538734895987631718400000),(7,13403157889109445765000),(8,22710906423213227546250),(9,8749283622057554874375),(10,3723099413641512712500),(11,4653874267051890890625),(12,146788621172521962559242240000),(13,77103065642481615971942400000),(14,-99779064285592540695000),(15,-80046637393292523318750),(16,61117561042302882807808),(17,-64968146726497314406400),(18,365953024)]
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
  apply positive_constant x one 439384137704302490883584494 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 439384137704302490883584494 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,19689570990235496434408),(1,2300220250996460199058),(2,590846974835556352),(3,20281282051440089137745494016),(4,52312898397948020270510899200),(5,11223849469708996886396928000),(6,9515872376492410403684352000),(7,3350785138582344784200),(8,5677719262597861995450),(9,2187318076574586178575),(10,930773649606206884500),(11,1163467062007758605625),(12,36697107831396372428567347200),(13,19275741480587190304899072000),(14,-24944733809446344504600),(15,-20011633466533448016750),(16,15273864911321607176192),(17,-16242015675221506260992),(18,365953024)]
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
  apply positive_constant x one 110669146329660391136338686 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 110669146329660391136338686 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,157514323107027513403496),(1,18399338164124056590962),(2,2279258828375588864),(3,162158096661080631500144115712),(4,418503725769784600294116556800),(5,89790911312547069092954112000),(6,76127076982376862926635008000),(7,26806315606587405721800),(8,45421812555606437473050),(9,17498567132077889846175),(10,7446198779607612700500),(11,9307748474509515875625),(12,293577240465371286773484748800),(13,154206130297635183877029888000),(14,-199558127293484020373400),(15,-160093273761563673060750),(16,122235121301986679455744),(17,-129936292621057883373568),(18,365953024)]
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
  apply positive_constant x one 878768269665974616441381918 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 878768269665974616441381918 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,157516566913415743361880),(1,18401761890194951822014),(2,4726775798684450816),(3,162250255373258559367227113472),(4,418503184504050826651002470400),(5,89790795182772099001614336000),(6,76126978524524170892673024000),(7,26806280937027272465400),(8,45421753809962878344150),(9,17498544500559469526025),(10,7446189149174242351500),(11,9307736436467802939375),(12,293576860771498341083539046400),(13,154205930857369474372337664000),(14,-199557869197869695020200),(15,-160093066707246210557250),(16,122190918507953771249664),(17,-129936124569835304648704),(18,365953024)]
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
  apply positive_constant x one 885353164894652763764922418 (by decide)
  apply checked_nonpos inputs (fun j => j < 19) weights (.node 885353164894652763764922418 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,107),(1,1366),(2,214),(3,448790528),(4,448790528),(5,897581056),(6,448790528),(7,214),(8,214),(9,-214),(10,107),(11,107),(12,1)]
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
  apply positive_constant x one 188816987 (by decide)
  apply checked_nonpos inputs (fun j => j < 13) weights (.node 188816987 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,106),(1,1366),(2,214),(3,448790528),(4,448790528),(5,897581056),(6,448790528),(7,214),(8,214),(9,-214),(10,107),(11,107),(12,1)]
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
  apply positive_constant x one 188816988 (by decide)
  apply checked_nonpos inputs (fun j => j < 13) weights (.node 188816988 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,288179153643802679810),(1,69565105347273695319),(2,3265413794234368),(3,257375079876706513941692416),(4,624632430521370053443584000),(5,234237161445513770041344000),(6,156158107630342513360896000),(7,312316215260685026721792000),(8,37230994136415127125),(9,74461988272830254250),(10,37230994136415127125),(11,468474322891027540082688000),(12,312316215260685026721792000),(13,-223385964818490762750),(14,-186154970682075635625),(15,175121951410609979392),(16,-186155148213459353600),(17,1048576)]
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
  apply positive_constant x one 27881978594603700881294356 (by decide)
  apply checked_nonpos inputs (fun j => j < 18) weights (.node 27881978594603700881294356 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,72045571853661515122),(1,17392130463901427167),(2,1692971274600448),(3,64376770002169970875695104),(4,156157905665516478419435520),(5,58559214624568679407288320),(6,39039476416379119604858880),(7,78078952832758239209717760),(8,9307736496062068845),(9,18615472992124137690),(10,9307736496062068845),(11,117118429249137358814576640),(12,78078952832758239209717760),(13,-55846418976372413070),(14,-46538682480310344225),(15,43764655906365636608),(16,-46538726863098871808),(17,1048576)]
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
  apply positive_constant x one 6972844527363412605388404 (by decide)
  apply checked_nonpos inputs (fun j => j < 18) weights (.node 6972844527363412605388404 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,576358303597501787474),(1,139130209803824894063),(2,6530827588468736),(3,514750156457588812014419968),(4,1249264853044133135206318080),(5,468474319891549925702369280),(6,312316213261033283801579520),(7,624632426522066567603159040),(8,74461987796076127005),(9,148923975592152254010),(10,74461987796076127005),(11,936948639783099851404738560),(12,624632426522066567603159040),(13,-446771926776456762030),(14,-372309938980380635025),(15,350243900578758393856),(16,-372310294043145797632),(17,1048576)]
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
  apply positive_constant x one 55763956831837338113066292 (by decide)
  apply checked_nonpos inputs (fun j => j < 18) weights (.node 55763956831837338113066292 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,576364571139188548830),(1,139137042820488920761),(2,13543770196803584),(3,515014156721535551136595968),(4,1249263237325524855674634240),(5,468473713997071820877987840),(6,312315809331381213918658560),(7,624631618662762427837317120),(8,74461891491742423515),(9,148923782983484847030),(10,74461891491742423515),(11,936947427994143641755975680),(12,624631618662762427837317120),(13,-446771348950454541090),(14,-372309457458712117575),(15,350117245008463527936),(16,-372309812521018064896),(17,1048576)]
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
  apply positive_constant x one 55782755861537237193584812 (by decide)
  apply checked_nonpos inputs (fun j => j < 18) weights (.node 55782755861537237193584812 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,107),(1,1366),(2,214),(3,448790528),(4,448790528),(5,897581056),(6,448790528),(7,214),(8,214),(9,-214),(10,107),(11,107),(12,1)]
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
  apply positive_constant x one 188816987 (by decide)
  apply checked_nonpos inputs (fun j => j < 13) weights (.node 188816987 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,106),(1,1366),(2,214),(3,448790528),(4,448790528),(5,897581056),(6,448790528),(7,214),(8,214),(9,-214),(10,107),(11,107),(12,1)]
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
  apply positive_constant x one 188816988 (by decide)
  apply checked_nonpos inputs (fun j => j < 13) weights (.node 188816988 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,288179153643802679810),(1,69565105347273695319),(2,3265413794234368),(3,257375079876706513941692416),(4,624632430521370053443584000),(5,234237161445513770041344000),(6,156158107630342513360896000),(7,312316215260685026721792000),(8,37230994136415127125),(9,74461988272830254250),(10,37230994136415127125),(11,468474322891027540082688000),(12,312316215260685026721792000),(13,-223385964818490762750),(14,-186154970682075635625),(15,175121951410609979392),(16,-186155148213459353600),(17,1048576)]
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
  apply positive_constant x one 27881978594603700881294356 (by decide)
  apply checked_nonpos inputs (fun j => j < 18) weights (.node 27881978594603700881294356 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,72045571853661515122),(1,17392130463901427167),(2,1692971274600448),(3,64376770002169970875695104),(4,156157905665516478419435520),(5,58559214624568679407288320),(6,39039476416379119604858880),(7,78078952832758239209717760),(8,9307736496062068845),(9,18615472992124137690),(10,9307736496062068845),(11,117118429249137358814576640),(12,78078952832758239209717760),(13,-55846418976372413070),(14,-46538682480310344225),(15,43764655906365636608),(16,-46538726863098871808),(17,1048576)]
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
  apply positive_constant x one 6972844527363412605388404 (by decide)
  apply checked_nonpos inputs (fun j => j < 18) weights (.node 6972844527363412605388404 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,576358303597501787474),(1,139130209803824894063),(2,6530827588468736),(3,514750156457588812014419968),(4,1249264853044133135206318080),(5,468474319891549925702369280),(6,312316213261033283801579520),(7,624632426522066567603159040),(8,74461987796076127005),(9,148923975592152254010),(10,74461987796076127005),(11,936948639783099851404738560),(12,624632426522066567603159040),(13,-446771926776456762030),(14,-372309938980380635025),(15,350243900578758393856),(16,-372310294043145797632),(17,1048576)]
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
  apply positive_constant x one 55763956831837338113066292 (by decide)
  apply checked_nonpos inputs (fun j => j < 18) weights (.node 55763956831837338113066292 .zero .zero) x ?_ (by decide +kernel)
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
private def weights : Weights := [(0,576364571139188548830),(1,139137042820488920761),(2,13543770196803584),(3,515014156721535551136595968),(4,1249263237325524855674634240),(5,468473713997071820877987840),(6,312315809331381213918658560),(7,624631618662762427837317120),(8,74461891491742423515),(9,148923782983484847030),(10,74461891491742423515),(11,936947427994143641755975680),(12,624631618662762427837317120),(13,-446771348950454541090),(14,-372309457458712117575),(15,350117245008463527936),(16,-372309812521018064896),(17,1048576)]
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
  apply positive_constant x one 55782755861537237193584812 (by decide)
  apply checked_nonpos inputs (fun j => j < 18) weights (.node 55782755861537237193584812 .zero .zero) x ?_ (by decide +kernel)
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
