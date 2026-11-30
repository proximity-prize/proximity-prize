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
  h6 : ((((6 : ℚ) * a.n0) + ((3 : ℚ) * (a.n1 - a.e1))) ≤ (20999 : ℚ))
  h7 : ((a.e1 + ((2 : ℚ) * a.exceptional) + ((6 : ℚ) * a.n3)) ≤ (59999 : ℚ))
  h8 : (((3 : ℚ) * a.tax) ≤ (a.t + ((2 : ℚ) * ((20971 : ℚ) + a.n0 + a.e1 + a.n3))))
  h9 : (((2097152 : ℚ) * ((x (5:Fin 21)) + (x (6:Fin 21)) + (x (7:Fin 21)) + (x (8:Fin 21)))) ≤ (1482999 : ℚ))
  h10 : (((3 : ℚ) * a.tax) ≤ (((2097152 : ℚ) * (x (10:Fin 21))) + ((2 : ℚ) * (a.n0 + a.n3 + (((a.wf + ((2097152 : ℚ) * (x (5:Fin 21)))) - ((2097152 : ℚ) * ((x (6:Fin 21)) + ((3 : ℚ) * (x (7:Fin 21))) + ((5 : ℚ) * (x (8:Fin 21))))) - (1048574 : ℚ)) - ((2097152 : ℚ) * (x (5:Fin 21)))) + ((2097152 : ℚ) * (x (6:Fin 21)))))))
  h11 : (((3 : ℚ) * a.tax) ≤ (((2097152 : ℚ) * (x (10:Fin 21))) + ((2 : ℚ) * (a.n0 + a.n3 + (((a.wf + ((2097152 : ℚ) * (x (5:Fin 21)))) - ((2097152 : ℚ) * ((x (6:Fin 21)) + ((3 : ℚ) * (x (7:Fin 21))) + ((5 : ℚ) * (x (8:Fin 21))))) - (1048574 : ℚ)) - ((2097152 : ℚ) * (x (5:Fin 21)))) + a.e1))))
  h12 : (((0 : ℚ) + ((-(1 : ℚ)) * (x (0:Fin 21))) + ((-(1 : ℚ)) * (x (1:Fin 21))) + ((-(1 : ℚ)) * (x (2:Fin 21))) + ((-(1 : ℚ)) * (x (3:Fin 21)))) ≤ (-(1 : ℚ)))
  h13 : (((0 : ℚ) + ((-(1 : ℚ)) * (x (0:Fin 21))) + ((1 : ℚ) * (x (5:Fin 21)))) ≤ (0 : ℚ))
  h14 : (((0 : ℚ) + ((-(1 : ℚ)) * (x (1:Fin 21))) + ((1 : ℚ) * (x (6:Fin 21)))) ≤ (0 : ℚ))
  h15 : (((0 : ℚ) + ((-(1 : ℚ)) * (x (3:Fin 21))) + ((1 : ℚ) * (x (8:Fin 21)))) ≤ (0 : ℚ))
  h16 : (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (0:Fin 21))) + ((1048576 : ℚ) * (x (1:Fin 21))) + ((3145728 : ℚ) * (x (2:Fin 21))) + ((-(1048576 : ℚ)) * (x (3:Fin 21))) + ((-(4194304 : ℚ)) * (x (4:Fin 21))) + ((1048576 : ℚ) * (x (10:Fin 21))) + ((-(5242880 : ℚ)) * (x (14:Fin 21))) + ((-(8388608 : ℚ)) * (x (15:Fin 21))) + ((-(3145728 : ℚ)) * (x (16:Fin 21))) + ((-(1048576 : ℚ)) * (x (17:Fin 21)))) ≤ (15 : ℚ))
  h17 : (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (10:Fin 21))) + ((8388608 : ℚ) * (x (11:Fin 21))) + ((1048576 : ℚ) * (x (17:Fin 21))) + ((-(4194304 : ℚ)) * (x (20:Fin 21)))) ≤ (-(10485745 : ℚ)))
  h18 : (((0 : ℚ) + ((-(2097152 : ℚ)) * (x (5:Fin 21))) + ((-(2097152 : ℚ)) * (x (6:Fin 21))) + ((-(2097152 : ℚ)) * (x (7:Fin 21))) + ((-(2097152 : ℚ)) * (x (8:Fin 21)))) ≤ (-(1482349 : ℚ)))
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
def Failure13 (a : RationalProfile) : Prop :=
  (((70803396 : ℚ) + ((-(521 : ℚ)) * a.tax) + ((-(360 : ℚ)) * a.n0) + ((-(360 : ℚ)) * a.n1) + ((1714 : ℚ) * a.n3) + ((270 : ℚ) * a.exceptional) + ((158 : ℚ) * a.e1)) < (0 : ℚ)) ∨
  (((70803397 : ℚ) + ((-(1 : ℚ)) * a.t) + ((-(520 : ℚ)) * a.tax) + ((-(360 : ℚ)) * a.n0) + ((-(360 : ℚ)) * a.n1) + ((1714 : ℚ) * a.n3) + ((270 : ℚ) * a.exceptional) + ((158 : ℚ) * a.e1)) < (0 : ℚ)) ∨
  (((-(167077688601 : ℚ)) + ((647513 : ℚ) * a.t) + ((-(29948 : ℚ)) * a.tax) + ((1670456 : ℚ) * a.n0) + ((835006 : ℚ) * a.n1) + ((-(748956 : ℚ)) * a.n3) + ((131792 : ℚ) * a.exceptional) + ((23221 : ℚ) * a.e1)) ≤ (0 : ℚ))
def Failure16 (a : RationalProfile) : Prop :=
  (((91173820 : ℚ) + ((-(765 : ℚ)) * a.tax) + ((-(518 : ℚ)) * a.n0) + ((-(408 : ℚ)) * a.n1) + ((390 : ℚ) * a.exceptional) + ((68 : ℚ) * a.e1)) < (0 : ℚ)) ∨
  (((91173821 : ℚ) + ((-(1 : ℚ)) * a.t) + ((-(764 : ℚ)) * a.tax) + ((-(518 : ℚ)) * a.n0) + ((-(408 : ℚ)) * a.n1) + ((390 : ℚ) * a.exceptional) + ((68 : ℚ) * a.e1)) < (0 : ℚ)) ∨
  (((-(219525939550 : ℚ)) + ((858703 : ℚ) * a.t) + ((-(55139 : ℚ)) * a.tax) + ((2135290 : ℚ) * a.n0) + ((1067336 : ℚ) * a.n1) + ((-(983507 : ℚ)) * a.n3) + ((123886 : ℚ) * a.exceptional) + ((16197 : ℚ) * a.e1)) ≤ (0 : ℚ))

theorem impossible (a : RationalProfile) (x : Fin 21→ℚ) (h : Common a x)
    (F13 : Failure13 a) (F16 : Failure16 a) : False := by
  rcases F13 with ha | ha | ha <;> rcases F16 with hb | hb | hb
  · linarith only [ha, hb, h.h0, h.h1, h.h2, h.h4, h.h6, h.h7, h.h9, h.h10, h.h15, h.h20, h.h21, h.h24, h.h25, h.h30]
  · linarith only [ha, hb, h.h0, h.h1, h.h2, h.h4, h.h6, h.h7, h.h9, h.h10, h.h15, h.h20, h.h21, h.h24, h.h25, h.h30]
  · linarith only [ha, hb, h.h0, h.h1, h.h2, h.h5, h.h6, h.h7, h.h9, h.h10, h.h15, h.h20, h.h21, h.h24, h.h25, h.h30]
  · linarith only [ha, hb, h.h0, h.h1, h.h2, h.h4, h.h5, h.h6, h.h7, h.h9, h.h10, h.h15, h.h20, h.h21, h.h24, h.h25, h.h30]
  · linarith only [ha, hb, h.h0, h.h1, h.h2, h.h4, h.h5, h.h6, h.h7, h.h9, h.h10, h.h15, h.h20, h.h21, h.h24, h.h25, h.h30]
  · linarith only [ha, hb, h.h0, h.h1, h.h2, h.h5, h.h6, h.h7, h.h9, h.h10, h.h15, h.h20, h.h21, h.h24, h.h25, h.h30]
  · linarith only [ha, hb, h.h0, h.h2, h.h5, h.h8, h.h9, h.h10, h.h12, h.h15, h.h16, h.h17, h.h19, h.h20, h.h21, h.h22, h.h23, h.h24, h.h25, h.h26, h.h27, h.h28, h.h29, h.h30]
  · linarith only [ha, hb, h.h0, h.h2, h.h5, h.h8, h.h9, h.h10, h.h12, h.h15, h.h16, h.h17, h.h19, h.h20, h.h21, h.h22, h.h23, h.h24, h.h25, h.h26, h.h27, h.h28, h.h29, h.h30]
  · linarith only [ha, hb, h.h0, h.h2, h.h3, h.h5, h.h11, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h22, h.h23, h.h24, h.h25, h.h26, h.h27, h.h28, h.h29, h.h31]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle.FinalFive
