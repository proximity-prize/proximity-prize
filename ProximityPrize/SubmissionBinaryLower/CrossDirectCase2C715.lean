import ProximityPrize.SubmissionBinaryLower.CrossDirectGroups
import ProximityPrize.SubmissionBinaryLower.CrossDirectExact00
import ProximityPrize.SubmissionBinaryLower.CrossDirectExact01
import ProximityPrize.SubmissionBinaryLower.CrossDirectExact02
import ProximityPrize.SubmissionBinaryLower.CrossDirectExact14
import ProximityPrize.SubmissionBinaryLower.CrossDirectExact15
import ProximityPrize.SubmissionBinaryLower.CrossDirectExact16
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.CrossDirect6412
set_option autoImplicit false
set_option maxHeartbeats 1200000
theorem impossible2C715 (x : ℕ → ℚ) (a0 : P0 x) (a2 : P2 x) (a4 : P4 x) (a5 : P5 x) (a6 : P6 x) (a7 : P7 x) (a8 : P8 x) (a9 : P9 x) (a10 : P10 x) (a11 : P11 x) (a12 : P12 x) (a13 : P13 x) (a14 : P14 x) (a15 : P15 x) (a16 : P16 x) (a17 : P17 x) (a18 : P18 x) (a100 : P100 x) (a702 : P702 x) (hCompanionUpper : GCompanionUpper x) (hFourthUpper : GFourthUpper x) (hPolarUpper : GPolarUpper x) (hPriceFailure : GPriceFailure x) (hSecondPlaneUpper : GSecondPlaneUpper x) (hold : Gold x) (a715 : P715 x) : False := by
  rcases hPriceFailure with a19 | a29 | a30 | a31 | a32 | a33
  ·
    exact reject0 x a2 a4 a7 a19 a100 a6
  ·
    exact reject1 x a2 a4 a7 a29 a100 a5 a6
  ·
    rcases hold with a219 | a229 | a230 | a231 | a232 | a233
    ·
      exact reject2 x a0 a2 a4 a30 a100 a219 a5
    ·
      exact reject3 x a0 a2 a4 a30 a100 a229 a5
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject170 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a30 a702 a715 a5 a6 a13
        ·
          exact reject171 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a30 a702 a715 a5 a6 a13
        ·
          exact reject172 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a30 a702 a715 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject173 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a30 a702 a715 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject174 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a30 a702 a715 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject175 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a30 a702 a715 a5 a6 a13 a16
            ·
              exact reject176 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a30 a702 a715 a5 a6 a13 a16
        ·
          exact reject177 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a30 a702 a715 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject170 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a30 a702 a715 a5 a6 a13
        ·
          exact reject171 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a30 a702 a715 a5 a6 a13
        ·
          exact reject172 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a30 a702 a715 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject173 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a30 a702 a715 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject174 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a30 a702 a715 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject175 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a30 a702 a715 a5 a6 a13 a16
            ·
              exact reject176 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a30 a702 a715 a5 a6 a13 a16
        ·
          exact reject177 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a30 a702 a715 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject170 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a30 a702 a715 a5 a6 a13
        ·
          exact reject171 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a30 a702 a715 a5 a6 a13
        ·
          exact reject172 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a30 a702 a715 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject173 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a30 a702 a715 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject174 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a30 a702 a715 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject175 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a30 a702 a715 a5 a6 a13 a16
            ·
              exact reject176 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a30 a702 a715 a5 a6 a13 a16
        ·
          exact reject177 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a30 a702 a715 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject170 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a30 a702 a715 a5 a6 a13
        ·
          exact reject171 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a30 a702 a715 a5 a6 a13
        ·
          exact reject172 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a30 a702 a715 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject173 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a30 a702 a715 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject174 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a30 a702 a715 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject175 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a30 a702 a715 a5 a6 a13 a16
            ·
              exact reject176 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a30 a702 a715 a5 a6 a13 a16
        ·
          exact reject177 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a30 a702 a715 a5 a6 a13
  ·
    rcases hold with a219 | a229 | a230 | a231 | a232 | a233
    ·
      exact reject12 x a0 a2 a4 a31 a100 a219 a5
    ·
      exact reject13 x a0 a2 a4 a31 a100 a229 a5
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject178 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a31 a702 a715 a5 a6 a13
        ·
          exact reject179 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a31 a702 a715 a5 a6 a13
        ·
          exact reject180 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a31 a702 a715 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject181 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a31 a702 a715 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject182 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a31 a702 a715 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject183 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a31 a702 a715 a5 a6 a13 a16
            ·
              exact reject184 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a31 a702 a715 a5 a6 a13 a16
        ·
          exact reject185 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a31 a702 a715 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject178 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a31 a702 a715 a5 a6 a13
        ·
          exact reject179 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a31 a702 a715 a5 a6 a13
        ·
          exact reject180 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a31 a702 a715 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject181 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a31 a702 a715 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject182 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a31 a702 a715 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject183 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a31 a702 a715 a5 a6 a13 a16
            ·
              exact reject184 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a31 a702 a715 a5 a6 a13 a16
        ·
          exact reject185 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a31 a702 a715 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject178 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a31 a702 a715 a5 a6 a13
        ·
          exact reject179 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a31 a702 a715 a5 a6 a13
        ·
          exact reject180 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a31 a702 a715 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject181 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a31 a702 a715 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject182 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a31 a702 a715 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject183 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a31 a702 a715 a5 a6 a13 a16
            ·
              exact reject184 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a31 a702 a715 a5 a6 a13 a16
        ·
          exact reject185 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a31 a702 a715 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject178 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a31 a702 a715 a5 a6 a13
        ·
          exact reject179 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a31 a702 a715 a5 a6 a13
        ·
          exact reject180 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a31 a702 a715 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject181 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a31 a702 a715 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject182 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a31 a702 a715 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject183 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a31 a702 a715 a5 a6 a13 a16
            ·
              exact reject184 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a31 a702 a715 a5 a6 a13 a16
        ·
          exact reject185 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a31 a702 a715 a5 a6 a13
  ·
    rcases hold with a219 | a229 | a230 | a231 | a232 | a233
    ·
      exact reject22 x a0 a2 a4 a32 a100 a219 a5
    ·
      exact reject23 x a0 a2 a4 a32 a100 a229 a5
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject186 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a32 a702 a715 a5 a6 a13
        ·
          exact reject187 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a32 a702 a715 a5 a6 a13
        ·
          exact reject188 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a32 a702 a715 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject189 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a32 a702 a715 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject190 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a32 a702 a715 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject191 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a32 a702 a715 a5 a6 a13 a16
            ·
              exact reject192 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a32 a702 a715 a5 a6 a13 a16
        ·
          exact reject193 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a32 a702 a715 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject186 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a32 a702 a715 a5 a6 a13
        ·
          exact reject187 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a32 a702 a715 a5 a6 a13
        ·
          exact reject188 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a32 a702 a715 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject189 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a32 a702 a715 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject190 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a32 a702 a715 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject191 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a32 a702 a715 a5 a6 a13 a16
            ·
              exact reject192 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a32 a702 a715 a5 a6 a13 a16
        ·
          exact reject193 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a32 a702 a715 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject186 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a32 a702 a715 a5 a6 a13
        ·
          exact reject187 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a32 a702 a715 a5 a6 a13
        ·
          exact reject188 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a32 a702 a715 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject189 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a32 a702 a715 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject190 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a32 a702 a715 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject191 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a32 a702 a715 a5 a6 a13 a16
            ·
              exact reject192 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a32 a702 a715 a5 a6 a13 a16
        ·
          exact reject193 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a32 a702 a715 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject186 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a32 a702 a715 a5 a6 a13
        ·
          exact reject187 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a32 a702 a715 a5 a6 a13
        ·
          exact reject188 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a32 a702 a715 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject189 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a32 a702 a715 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject190 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a32 a702 a715 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject191 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a32 a702 a715 a5 a6 a13 a16
            ·
              exact reject192 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a32 a702 a715 a5 a6 a13 a16
        ·
          exact reject193 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a32 a702 a715 a5 a6 a13
  ·
    rcases hold with a219 | a229 | a230 | a231 | a232 | a233
    ·
      exact reject32 x a0 a2 a4 a33 a100 a219 a5
    ·
      exact reject33 x a0 a2 a4 a33 a100 a229 a5
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject194 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a33 a702 a715 a5 a6 a13
        ·
          exact reject195 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a33 a702 a715 a5 a6 a13
        ·
          exact reject196 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a33 a702 a715 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject197 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a33 a702 a715 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject198 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a33 a702 a715 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject199 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a33 a702 a715 a5 a6 a13 a16
            ·
              exact reject200 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a33 a702 a715 a5 a6 a13 a16
        ·
          exact reject201 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a33 a702 a715 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject194 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a33 a702 a715 a5 a6 a13
        ·
          exact reject195 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a33 a702 a715 a5 a6 a13
        ·
          exact reject196 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a33 a702 a715 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject197 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a33 a702 a715 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject198 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a33 a702 a715 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject199 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a33 a702 a715 a5 a6 a13 a16
            ·
              exact reject200 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a33 a702 a715 a5 a6 a13 a16
        ·
          exact reject201 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a33 a702 a715 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject194 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a33 a702 a715 a5 a6 a13
        ·
          exact reject195 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a33 a702 a715 a5 a6 a13
        ·
          exact reject196 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a33 a702 a715 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject197 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a33 a702 a715 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject198 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a33 a702 a715 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject199 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a33 a702 a715 a5 a6 a13 a16
            ·
              exact reject200 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a33 a702 a715 a5 a6 a13 a16
        ·
          exact reject201 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a33 a702 a715 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject194 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a33 a702 a715 a5 a6 a13
        ·
          exact reject195 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a33 a702 a715 a5 a6 a13
        ·
          exact reject196 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a33 a702 a715 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject197 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a33 a702 a715 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject198 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a33 a702 a715 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject199 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a33 a702 a715 a5 a6 a13 a16
            ·
              exact reject200 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a33 a702 a715 a5 a6 a13 a16
        ·
          exact reject201 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a33 a702 a715 a5 a6 a13
end ProximityPrize.SubmissionBinaryLower.CrossDirect6412
