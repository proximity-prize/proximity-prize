import ProximityPrize.SubmissionBinaryLower.CrossDirectGroups
import ProximityPrize.SubmissionBinaryLower.CrossDirectExact00
import ProximityPrize.SubmissionBinaryLower.CrossDirectExact01
import ProximityPrize.SubmissionBinaryLower.CrossDirectExact02
import ProximityPrize.SubmissionBinaryLower.CrossDirectExact11
import ProximityPrize.SubmissionBinaryLower.CrossDirectExact12
import ProximityPrize.SubmissionBinaryLower.CrossDirectExact13
import ProximityPrize.SubmissionBinaryLower.CrossDirectExact14
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.CrossDirect6412
set_option autoImplicit false
set_option maxHeartbeats 1200000
theorem impossible1C714 (x : ℕ → ℚ) (a0 : P0 x) (a2 : P2 x) (a4 : P4 x) (a5 : P5 x) (a6 : P6 x) (a7 : P7 x) (a8 : P8 x) (a9 : P9 x) (a10 : P10 x) (a11 : P11 x) (a12 : P12 x) (a13 : P13 x) (a14 : P14 x) (a15 : P15 x) (a16 : P16 x) (a17 : P17 x) (a18 : P18 x) (a100 : P100 x) (a702 : P702 x) (hCompanionUpper : GCompanionUpper x) (hFourthUpper : GFourthUpper x) (hPolarUpper : GPolarUpper x) (hPriceFailure : GPriceFailure x) (hSecondPlaneUpper : GSecondPlaneUpper x) (hold : Gold x) (a714 : P714 x) : False := by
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
          exact reject138 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a30 a702 a714 a5 a6 a13
        ·
          exact reject139 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a30 a702 a714 a5 a6 a13
        ·
          exact reject140 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a30 a702 a714 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject141 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a30 a702 a714 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject142 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a30 a702 a714 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject143 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a30 a702 a714 a5 a6 a13 a16
            ·
              exact reject144 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a30 a702 a714 a5 a6 a13 a16
        ·
          exact reject145 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a30 a702 a714 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject138 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a30 a702 a714 a5 a6 a13
        ·
          exact reject139 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a30 a702 a714 a5 a6 a13
        ·
          exact reject140 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a30 a702 a714 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject141 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a30 a702 a714 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject142 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a30 a702 a714 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject143 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a30 a702 a714 a5 a6 a13 a16
            ·
              exact reject144 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a30 a702 a714 a5 a6 a13 a16
        ·
          exact reject145 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a30 a702 a714 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject138 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a30 a702 a714 a5 a6 a13
        ·
          exact reject139 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a30 a702 a714 a5 a6 a13
        ·
          exact reject140 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a30 a702 a714 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject141 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a30 a702 a714 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject142 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a30 a702 a714 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject143 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a30 a702 a714 a5 a6 a13 a16
            ·
              exact reject144 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a30 a702 a714 a5 a6 a13 a16
        ·
          exact reject145 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a30 a702 a714 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject138 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a30 a702 a714 a5 a6 a13
        ·
          exact reject139 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a30 a702 a714 a5 a6 a13
        ·
          exact reject140 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a30 a702 a714 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject141 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a30 a702 a714 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject142 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a30 a702 a714 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject143 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a30 a702 a714 a5 a6 a13 a16
            ·
              exact reject144 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a30 a702 a714 a5 a6 a13 a16
        ·
          exact reject145 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a30 a702 a714 a5 a6 a13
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
          exact reject146 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a31 a702 a714 a5 a6 a13
        ·
          exact reject147 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a31 a702 a714 a5 a6 a13
        ·
          exact reject148 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a31 a702 a714 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject149 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a31 a702 a714 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject150 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a31 a702 a714 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject151 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a31 a702 a714 a5 a6 a13 a16
            ·
              exact reject152 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a31 a702 a714 a5 a6 a13 a16
        ·
          exact reject153 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a31 a702 a714 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject146 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a31 a702 a714 a5 a6 a13
        ·
          exact reject147 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a31 a702 a714 a5 a6 a13
        ·
          exact reject148 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a31 a702 a714 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject149 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a31 a702 a714 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject150 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a31 a702 a714 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject151 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a31 a702 a714 a5 a6 a13 a16
            ·
              exact reject152 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a31 a702 a714 a5 a6 a13 a16
        ·
          exact reject153 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a31 a702 a714 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject146 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a31 a702 a714 a5 a6 a13
        ·
          exact reject147 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a31 a702 a714 a5 a6 a13
        ·
          exact reject148 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a31 a702 a714 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject149 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a31 a702 a714 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject150 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a31 a702 a714 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject151 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a31 a702 a714 a5 a6 a13 a16
            ·
              exact reject152 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a31 a702 a714 a5 a6 a13 a16
        ·
          exact reject153 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a31 a702 a714 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject146 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a31 a702 a714 a5 a6 a13
        ·
          exact reject147 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a31 a702 a714 a5 a6 a13
        ·
          exact reject148 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a31 a702 a714 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject149 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a31 a702 a714 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject150 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a31 a702 a714 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject151 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a31 a702 a714 a5 a6 a13 a16
            ·
              exact reject152 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a31 a702 a714 a5 a6 a13 a16
        ·
          exact reject153 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a31 a702 a714 a5 a6 a13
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
          exact reject154 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a32 a702 a714 a5 a6 a13
        ·
          exact reject155 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a32 a702 a714 a5 a6 a13
        ·
          exact reject156 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a32 a702 a714 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject157 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a32 a702 a714 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject158 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a32 a702 a714 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject159 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a32 a702 a714 a5 a6 a13 a16
            ·
              exact reject160 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a32 a702 a714 a5 a6 a13 a16
        ·
          exact reject161 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a32 a702 a714 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject154 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a32 a702 a714 a5 a6 a13
        ·
          exact reject155 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a32 a702 a714 a5 a6 a13
        ·
          exact reject156 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a32 a702 a714 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject157 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a32 a702 a714 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject158 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a32 a702 a714 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject159 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a32 a702 a714 a5 a6 a13 a16
            ·
              exact reject160 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a32 a702 a714 a5 a6 a13 a16
        ·
          exact reject161 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a32 a702 a714 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject154 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a32 a702 a714 a5 a6 a13
        ·
          exact reject155 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a32 a702 a714 a5 a6 a13
        ·
          exact reject156 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a32 a702 a714 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject157 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a32 a702 a714 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject158 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a32 a702 a714 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject159 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a32 a702 a714 a5 a6 a13 a16
            ·
              exact reject160 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a32 a702 a714 a5 a6 a13 a16
        ·
          exact reject161 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a32 a702 a714 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject154 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a32 a702 a714 a5 a6 a13
        ·
          exact reject155 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a32 a702 a714 a5 a6 a13
        ·
          exact reject156 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a32 a702 a714 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject157 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a32 a702 a714 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject158 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a32 a702 a714 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject159 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a32 a702 a714 a5 a6 a13 a16
            ·
              exact reject160 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a32 a702 a714 a5 a6 a13 a16
        ·
          exact reject161 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a32 a702 a714 a5 a6 a13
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
          exact reject162 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a33 a702 a714 a5 a6 a13
        ·
          exact reject163 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a33 a702 a714 a5 a6 a13
        ·
          exact reject164 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a33 a702 a714 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject165 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a33 a702 a714 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject166 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a33 a702 a714 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject167 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a33 a702 a714 a5 a6 a13 a16
            ·
              exact reject168 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a33 a702 a714 a5 a6 a13 a16
        ·
          exact reject169 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a33 a702 a714 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject162 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a33 a702 a714 a5 a6 a13
        ·
          exact reject163 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a33 a702 a714 a5 a6 a13
        ·
          exact reject164 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a33 a702 a714 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject165 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a33 a702 a714 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject166 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a33 a702 a714 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject167 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a33 a702 a714 a5 a6 a13 a16
            ·
              exact reject168 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a33 a702 a714 a5 a6 a13 a16
        ·
          exact reject169 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a33 a702 a714 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject162 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a33 a702 a714 a5 a6 a13
        ·
          exact reject163 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a33 a702 a714 a5 a6 a13
        ·
          exact reject164 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a33 a702 a714 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject165 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a33 a702 a714 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject166 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a33 a702 a714 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject167 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a33 a702 a714 a5 a6 a13 a16
            ·
              exact reject168 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a33 a702 a714 a5 a6 a13 a16
        ·
          exact reject169 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a33 a702 a714 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject162 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a33 a702 a714 a5 a6 a13
        ·
          exact reject163 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a33 a702 a714 a5 a6 a13
        ·
          exact reject164 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a33 a702 a714 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject165 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a33 a702 a714 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject166 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a33 a702 a714 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject167 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a33 a702 a714 a5 a6 a13 a16
            ·
              exact reject168 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a33 a702 a714 a5 a6 a13 a16
        ·
          exact reject169 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a33 a702 a714 a5 a6 a13
end ProximityPrize.SubmissionBinaryLower.CrossDirect6412
