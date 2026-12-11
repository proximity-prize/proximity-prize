import ProximityPrize.SubmissionBinaryLower.CrossDirectGroups
import ProximityPrize.SubmissionBinaryLower.CrossDirectExact00
import ProximityPrize.SubmissionBinaryLower.CrossDirectExact01
import ProximityPrize.SubmissionBinaryLower.CrossDirectExact02
import ProximityPrize.SubmissionBinaryLower.CrossDirectExact08
import ProximityPrize.SubmissionBinaryLower.CrossDirectExact09
import ProximityPrize.SubmissionBinaryLower.CrossDirectExact10
import ProximityPrize.SubmissionBinaryLower.CrossDirectExact11
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.CrossDirect6412
set_option autoImplicit false
set_option maxHeartbeats 1200000
theorem impossible1C713 (x : ℕ → ℚ) (a0 : P0 x) (a2 : P2 x) (a4 : P4 x) (a5 : P5 x) (a6 : P6 x) (a7 : P7 x) (a8 : P8 x) (a9 : P9 x) (a10 : P10 x) (a11 : P11 x) (a12 : P12 x) (a13 : P13 x) (a14 : P14 x) (a15 : P15 x) (a16 : P16 x) (a17 : P17 x) (a18 : P18 x) (a100 : P100 x) (a702 : P702 x) (hCompanionUpper : GCompanionUpper x) (hFourthUpper : GFourthUpper x) (hPolarUpper : GPolarUpper x) (hPriceFailure : GPriceFailure x) (hSecondPlaneUpper : GSecondPlaneUpper x) (hold : Gold x) (a713 : P713 x) : False := by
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
          exact reject106 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a30 a702 a713 a5 a6 a13
        ·
          exact reject107 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a30 a702 a713 a5 a6 a13
        ·
          exact reject108 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a30 a702 a713 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject109 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a30 a702 a713 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject110 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a30 a702 a713 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject111 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a30 a702 a713 a5 a6 a13 a16
            ·
              exact reject112 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a30 a702 a713 a5 a6 a13 a16
        ·
          exact reject113 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a30 a702 a713 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject106 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a30 a702 a713 a5 a6 a13
        ·
          exact reject107 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a30 a702 a713 a5 a6 a13
        ·
          exact reject108 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a30 a702 a713 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject109 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a30 a702 a713 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject110 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a30 a702 a713 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject111 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a30 a702 a713 a5 a6 a13 a16
            ·
              exact reject112 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a30 a702 a713 a5 a6 a13 a16
        ·
          exact reject113 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a30 a702 a713 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject106 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a30 a702 a713 a5 a6 a13
        ·
          exact reject107 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a30 a702 a713 a5 a6 a13
        ·
          exact reject108 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a30 a702 a713 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject109 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a30 a702 a713 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject110 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a30 a702 a713 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject111 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a30 a702 a713 a5 a6 a13 a16
            ·
              exact reject112 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a30 a702 a713 a5 a6 a13 a16
        ·
          exact reject113 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a30 a702 a713 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject106 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a30 a702 a713 a5 a6 a13
        ·
          exact reject107 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a30 a702 a713 a5 a6 a13
        ·
          exact reject108 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a30 a702 a713 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject109 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a30 a702 a713 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject110 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a30 a702 a713 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject111 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a30 a702 a713 a5 a6 a13 a16
            ·
              exact reject112 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a30 a702 a713 a5 a6 a13 a16
        ·
          exact reject113 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a30 a702 a713 a5 a6 a13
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
          exact reject114 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a31 a702 a713 a5 a6 a13
        ·
          exact reject115 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a31 a702 a713 a5 a6 a13
        ·
          exact reject116 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a31 a702 a713 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject117 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a31 a702 a713 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject118 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a31 a702 a713 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject119 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a31 a702 a713 a5 a6 a13 a16
            ·
              exact reject120 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a31 a702 a713 a5 a6 a13 a16
        ·
          exact reject121 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a31 a702 a713 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject114 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a31 a702 a713 a5 a6 a13
        ·
          exact reject115 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a31 a702 a713 a5 a6 a13
        ·
          exact reject116 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a31 a702 a713 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject117 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a31 a702 a713 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject118 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a31 a702 a713 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject119 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a31 a702 a713 a5 a6 a13 a16
            ·
              exact reject120 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a31 a702 a713 a5 a6 a13 a16
        ·
          exact reject121 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a31 a702 a713 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject114 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a31 a702 a713 a5 a6 a13
        ·
          exact reject115 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a31 a702 a713 a5 a6 a13
        ·
          exact reject116 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a31 a702 a713 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject117 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a31 a702 a713 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject118 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a31 a702 a713 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject119 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a31 a702 a713 a5 a6 a13 a16
            ·
              exact reject120 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a31 a702 a713 a5 a6 a13 a16
        ·
          exact reject121 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a31 a702 a713 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject114 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a31 a702 a713 a5 a6 a13
        ·
          exact reject115 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a31 a702 a713 a5 a6 a13
        ·
          exact reject116 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a31 a702 a713 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject117 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a31 a702 a713 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject118 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a31 a702 a713 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject119 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a31 a702 a713 a5 a6 a13 a16
            ·
              exact reject120 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a31 a702 a713 a5 a6 a13 a16
        ·
          exact reject121 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a31 a702 a713 a5 a6 a13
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
          exact reject122 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a32 a702 a713 a5 a6 a13
        ·
          exact reject123 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a32 a702 a713 a5 a6 a13
        ·
          exact reject124 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a32 a702 a713 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject125 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a32 a702 a713 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject126 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a32 a702 a713 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject127 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a32 a702 a713 a5 a6 a13 a16
            ·
              exact reject128 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a32 a702 a713 a5 a6 a13 a16
        ·
          exact reject129 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a32 a702 a713 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject122 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a32 a702 a713 a5 a6 a13
        ·
          exact reject123 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a32 a702 a713 a5 a6 a13
        ·
          exact reject124 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a32 a702 a713 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject125 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a32 a702 a713 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject126 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a32 a702 a713 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject127 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a32 a702 a713 a5 a6 a13 a16
            ·
              exact reject128 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a32 a702 a713 a5 a6 a13 a16
        ·
          exact reject129 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a32 a702 a713 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject122 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a32 a702 a713 a5 a6 a13
        ·
          exact reject123 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a32 a702 a713 a5 a6 a13
        ·
          exact reject124 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a32 a702 a713 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject125 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a32 a702 a713 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject126 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a32 a702 a713 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject127 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a32 a702 a713 a5 a6 a13 a16
            ·
              exact reject128 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a32 a702 a713 a5 a6 a13 a16
        ·
          exact reject129 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a32 a702 a713 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject122 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a32 a702 a713 a5 a6 a13
        ·
          exact reject123 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a32 a702 a713 a5 a6 a13
        ·
          exact reject124 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a32 a702 a713 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject125 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a32 a702 a713 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject126 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a32 a702 a713 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject127 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a32 a702 a713 a5 a6 a13 a16
            ·
              exact reject128 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a32 a702 a713 a5 a6 a13 a16
        ·
          exact reject129 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a32 a702 a713 a5 a6 a13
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
          exact reject130 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a33 a702 a713 a5 a6 a13
        ·
          exact reject131 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a33 a702 a713 a5 a6 a13
        ·
          exact reject132 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a33 a702 a713 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject133 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a33 a702 a713 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject134 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a33 a702 a713 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject135 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a33 a702 a713 a5 a6 a13 a16
            ·
              exact reject136 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a33 a702 a713 a5 a6 a13 a16
        ·
          exact reject137 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a33 a702 a713 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject130 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a33 a702 a713 a5 a6 a13
        ·
          exact reject131 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a33 a702 a713 a5 a6 a13
        ·
          exact reject132 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a33 a702 a713 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject133 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a33 a702 a713 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject134 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a33 a702 a713 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject135 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a33 a702 a713 a5 a6 a13 a16
            ·
              exact reject136 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a33 a702 a713 a5 a6 a13 a16
        ·
          exact reject137 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a33 a702 a713 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject130 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a33 a702 a713 a5 a6 a13
        ·
          exact reject131 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a33 a702 a713 a5 a6 a13
        ·
          exact reject132 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a33 a702 a713 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject133 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a33 a702 a713 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject134 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a33 a702 a713 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject135 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a33 a702 a713 a5 a6 a13 a16
            ·
              exact reject136 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a33 a702 a713 a5 a6 a13 a16
        ·
          exact reject137 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a33 a702 a713 a5 a6 a13
    ·
      rcases hCompanionUpper with a20 | a28
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject130 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a21 a33 a702 a713 a5 a6 a13
        ·
          exact reject131 x a0 a2 a4 a8 a10 a11 a14 a15 a17 a18 a20 a26 a33 a702 a713 a5 a6 a13
        ·
          exact reject132 x a0 a2 a4 a8 a9 a10 a11 a14 a15 a17 a18 a20 a27 a33 a702 a713 a5 a6 a13
      ·
        rcases hFourthUpper with a21 | a26 | a27
        ·
          exact reject133 x a0 a2 a4 a8 a10 a11 a12 a14 a15 a17 a18 a21 a28 a33 a702 a713 a5 a6 a13
        ·
          rcases hPolarUpper with a22 | a25
          ·
            exact reject134 x a0 a2 a4 a8 a11 a12 a14 a15 a17 a18 a22 a26 a28 a33 a702 a713 a5 a6 a13
          ·
            rcases hSecondPlaneUpper with a23 | a24
            ·
              exact reject135 x a0 a2 a4 a8 a11 a12 a17 a18 a23 a25 a28 a33 a702 a713 a5 a6 a13 a16
            ·
              exact reject136 x a0 a2 a4 a8 a11 a12 a17 a18 a24 a25 a28 a33 a702 a713 a5 a6 a13 a16
        ·
          exact reject137 x a0 a2 a4 a8 a9 a10 a11 a12 a14 a15 a17 a18 a27 a28 a33 a702 a713 a5 a6 a13
end ProximityPrize.SubmissionBinaryLower.CrossDirect6412
