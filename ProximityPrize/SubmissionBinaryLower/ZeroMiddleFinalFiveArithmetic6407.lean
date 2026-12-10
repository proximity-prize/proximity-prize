import Mathlib
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle.FinalFive
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 6000000

structure RationalProfile where
  wf : ℚ
  tax : ℚ
  n0 : ℚ
  n1 : ℚ
  n3 : ℚ
  exceptional : ℚ
  e1 : ℚ
  t : ℚ

structure Common (a : RationalProfile) (x : Fin 21→ℚ) : Prop where
  h0 : (a.n0 ≥ (0 : ℚ))
  h1 : (a.n3 ≥ (0 : ℚ))
  h2 : (a.exceptional ≥ (0 : ℚ))
  h3 : (a.e1 ≤ a.n1)
  h4 : (a.wf ≤ ((5518542 : ℚ) + ((2 : ℚ) * a.n3)))
  h5 : (a.t = (a.wf - (5242874 : ℚ)))
  h6 : ((((6 : ℚ) * a.n0) + ((3 : ℚ) * (a.n1 - a.e1))) ≤ (26394 : ℚ))
  h7 : ((a.e1 + ((2 : ℚ) * a.exceptional) + ((6 : ℚ) * a.n3)) ≤ (73547 : ℚ))
  h8 : (((3 : ℚ) * a.tax) ≤ (a.t + ((2 : ℚ) * ((20971 : ℚ) + a.n0 + a.e1 + a.n3))))
  h9 : (((2097152 : ℚ) * ((x (5:Fin 21)) + (x (6:Fin 21)) + (x (7:Fin 21)) + (x (8:Fin 21)))) ≤ (1482999 : ℚ))
  h10 : (((3 : ℚ) * a.tax) ≤ (((2097152 : ℚ) * (x (10:Fin 21))) + ((2 : ℚ) * (a.n0 + a.n3 + (((a.wf + ((2097152 : ℚ) * (x (5:Fin 21)))) - ((2097152 : ℚ) * ((x (6:Fin 21)) + ((3 : ℚ) * (x (7:Fin 21))) + ((5 : ℚ) * (x (8:Fin 21))))) - (1048574 : ℚ)) - ((2097152 : ℚ) * (x (5:Fin 21)))) + ((2097152 : ℚ) * (x (6:Fin 21)))))))
  h11 : (((3 : ℚ) * a.tax) ≤ (((2097152 : ℚ) * (x (10:Fin 21))) + ((2 : ℚ) * (a.n0 + a.n3 + (((a.wf + ((2097152 : ℚ) * (x (5:Fin 21)))) - ((2097152 : ℚ) * ((x (6:Fin 21)) + ((3 : ℚ) * (x (7:Fin 21))) + ((5 : ℚ) * (x (8:Fin 21))))) - (1048574 : ℚ)) - ((2097152 : ℚ) * (x (5:Fin 21)))) + a.e1))))
  h12 : (((0 : ℚ) + ((-(1 : ℚ)) * (x (0:Fin 21))) + ((-(1 : ℚ)) * (x (1:Fin 21))) + ((-(1 : ℚ)) * (x (2:Fin 21))) + ((-(1 : ℚ)) * (x (3:Fin 21)))) ≤ (-(1 : ℚ)))
  h13 : (((0 : ℚ) + ((-(1 : ℚ)) * (x (0:Fin 21))) + ((1 : ℚ) * (x (5:Fin 21)))) ≤ (0 : ℚ))
  h14 : (((0 : ℚ) + ((-(1 : ℚ)) * (x (1:Fin 21))) + ((1 : ℚ) * (x (6:Fin 21)))) ≤ (0 : ℚ))
  h15 : (((0 : ℚ) + ((-(1 : ℚ)) * (x (3:Fin 21))) + ((1 : ℚ) * (x (8:Fin 21)))) ≤ (0 : ℚ))
  h16 : (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (0:Fin 21))) + ((2097152 : ℚ) * (x (1:Fin 21))) + ((3145728 : ℚ) * (x (2:Fin 21))) + ((-(1048576 : ℚ)) * (x (3:Fin 21))) + ((-(4194304 : ℚ)) * (x (4:Fin 21))) + ((1048576 : ℚ) * (x (10:Fin 21))) + ((-(6291456 : ℚ)) * (x (14:Fin 21))) + ((-(8388608 : ℚ)) * (x (15:Fin 21))) + ((-(3145728 : ℚ)) * (x (16:Fin 21))) + ((-(1048576 : ℚ)) * (x (17:Fin 21))) + ((1048576 : ℚ) * (x (18:Fin 21)))) ≤ (15 : ℚ))
  h17 : (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (10:Fin 21))) + ((8388608 : ℚ) * (x (11:Fin 21))) + ((1048576 : ℚ) * (x (17:Fin 21))) + ((-(4194304 : ℚ)) * (x (20:Fin 21)))) ≤ (-(10485745 : ℚ)))
  h18 : (((0 : ℚ) + ((-(2097152 : ℚ)) * (x (5:Fin 21))) + ((-(2097152 : ℚ)) * (x (6:Fin 21))) + ((-(2097152 : ℚ)) * (x (7:Fin 21))) + ((-(2097152 : ℚ)) * (x (8:Fin 21)))) ≤ (-(1482188 : ℚ)))
  h19 : (((0 : ℚ) + ((1 : ℚ) * (x (2:Fin 21))) + ((3 : ℚ) * (x (3:Fin 21))) + ((2 : ℚ) * (x (4:Fin 21))) + ((-(1 : ℚ)) * (x (11:Fin 21))) + ((1 : ℚ) * (x (14:Fin 21))) + ((1 : ℚ) * (x (15:Fin 21))) + ((1 : ℚ) * (x (16:Fin 21)))) ≤ (0 : ℚ))
  h20 : (((0 : ℚ) + ((1048576 : ℚ) * (x (10:Fin 21))) + ((-(524288 : ℚ)) * (x (20:Fin 21)))) ≤ (-(2621425 : ℚ)))
  h21 : (((a.wf + ((2097152 : ℚ) * (x (5:Fin 21)))) - ((2097152 : ℚ) * ((x (6:Fin 21)) + ((3 : ℚ) * (x (7:Fin 21))) + ((5 : ℚ) * (x (8:Fin 21))))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h22 : (a.n0 = ((2097152 : ℚ) * (x (0:Fin 21))))
  h23 : (a.n1 = ((2097152 : ℚ) * (x (1:Fin 21))))
  h24 : (a.n3 = ((2097152 : ℚ) * (x (3:Fin 21))))
  h25 : (a.wf = ((1048575 : ℚ) * (x (20:Fin 21))))
  h26 : ((x (14:Fin 21)) ≥ (0 : ℚ))
  h27 : ((x (16:Fin 21)) ≥ (0 : ℚ))
  h28 : ((x (3:Fin 21)) ≥ (0 : ℚ))
  h29 : ((x (4:Fin 21)) ≥ (0 : ℚ))
  h30 : ((x (5:Fin 21)) ≥ (0 : ℚ))
  h31 : ((x (8:Fin 21)) ≥ (0 : ℚ))
  h32 : ((x (18:Fin 21)) ≥ (0 : ℚ))
  h33 : (a.e1 ≤ ((2097152 : ℚ) * ((x (14:Fin 21)) + (x (16:Fin 21)) + (x (18:Fin 21)))))
  h34 : (a.e1 ≥ (0 : ℚ))

def Failure13 (a : RationalProfile) : Prop :=
  ((1363711299 : ℚ) + ((-4400 : ℚ) * a.tax) + ((-3400 : ℚ) * a.n0) + ((-3400 : ℚ) * a.n1) + ((-3400 : ℚ) * a.exceptional) < (0 : ℚ)) ∨
  ((1363711300 : ℚ) + ((-1 : ℚ) * a.t) + ((-4399 : ℚ) * a.tax) + ((-3400 : ℚ) * a.n0) + ((-3400 : ℚ) * a.n1) + ((-3400 : ℚ) * a.exceptional) < (0 : ℚ)) ∨
  (((-253709919334 : ℚ) + ((1000000 : ℚ) * a.t) + ((-89586 : ℚ) * a.tax) + ((2345076 : ℚ) * a.n0) + ((1172461 : ℚ) * a.n1) + ((-1113598 : ℚ) * a.n3) + ((9 : ℚ) * a.exceptional) + ((0 : ℚ) * a.e1)) ≤ (0 : ℚ))

def Failure16 (a : RationalProfile) : Prop :=
  ((954388194 : ℚ) + ((-3080 : ℚ) * a.tax) + ((-2380 : ℚ) * a.n0) + ((-2380 : ℚ) * a.n1) + ((-2380 : ℚ) * a.exceptional) < (0 : ℚ)) ∨
  ((954388195 : ℚ) + ((-1 : ℚ) * a.t) + ((-3079 : ℚ) * a.tax) + ((-2380 : ℚ) * a.n0) + ((-2380 : ℚ) * a.n1) + ((-2380 : ℚ) * a.exceptional) < (0 : ℚ)) ∨
  (((-253757926414 : ℚ) + ((1000000 : ℚ) * a.t) + ((-89595 : ℚ) * a.tax) + ((2345123 : ℚ) * a.n0) + ((1172450 : ℚ) * a.n1) + ((-1113486 : ℚ) * a.n3) + ((11 : ℚ) * a.exceptional) + ((0 : ℚ) * a.e1)) ≤ (0 : ℚ))

theorem impossible_low (a : RationalProfile) (x : Fin 21→ℚ) (h : Common a x)
    (F13 : Failure13 a) : False := by
  rcases F13 with ha | ha | ha
  · linarith only [ha, h.h0, h.h1, h.h2, h.h4, h.h6, h.h7, h.h9, h.h10, h.h15, h.h20, h.h21, h.h24, h.h25, h.h30, h.h34]
  · linarith only [ha, h.h0, h.h1, h.h2, h.h4, h.h5, h.h6, h.h7, h.h9, h.h10, h.h15, h.h20, h.h21, h.h24, h.h25, h.h30, h.h34]
  · linarith only [ha, h.h0, h.h1, h.h2, h.h3, h.h5, h.h6, h.h8, h.h11, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h22, h.h23, h.h24, h.h25, h.h26, h.h27, h.h29, h.h31, h.h32, h.h33, h.h34]

theorem impossible_hi (a : RationalProfile) (x : Fin 21→ℚ) (h : Common a x)
    (hgap : (5506639 : ℚ) ≤ a.wf + 4 * a.n0 + 2 * a.n1)
    (F16 : Failure16 a) : False := by
  rcases F16 with ha | ha | ha
  · linarith only [ha, h.h0, h.h1, h.h2, h.h4, h.h6, h.h7, h.h9, h.h10, h.h15, h.h20, h.h21, h.h24, h.h25, h.h30, h.h34]
  · linarith only [ha, h.h0, h.h1, h.h2, h.h4, h.h5, h.h6, h.h7, h.h9, h.h10, h.h15, h.h20, h.h21, h.h24, h.h25, h.h30, h.h34]
  · linarith only [ha, hgap, h.h0, h.h1, h.h2, h.h3, h.h5, h.h6, h.h8, h.h11, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h22, h.h23, h.h24, h.h25, h.h26, h.h27, h.h29, h.h31, h.h32, h.h33, h.h34]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle.FinalFive
