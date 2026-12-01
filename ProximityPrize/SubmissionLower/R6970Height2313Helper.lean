import ProximityPrize.SubmissionLower.R6966ProofNearTerminalGeometry

section ZMerged_R6970Height2313Free
set_option Elab.async false

namespace Research6970.Height2313

open _root_.Lower6960 _root_.Research6969

namespace Research6969.TransitionBanks
open _root_.Research6969
open _root_.Research6969.TransitionBanks
set_option maxRecDepth 30000
set_option maxHeartbeats 0


theorem free103_0 : TransitionSources.Free 2313 18 (bank103 3373) := by
  have left : TransitionArithmetic.value (TransitionSources.request 18 (bank103 3373)) 2313 = 83909276385228 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 18 (bank103 3373)) 2314 = 127894435125184 := by decide +kernel
  refine ⟨rank103 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free103_1 : TransitionSources.Free 2313 25 (bank103 5586) := by
  have left : TransitionArithmetic.value (TransitionSources.request 25 (bank103 5586)) 2313 = 233560905226666 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 25 (bank103 5586)) 2314 = 354155499352564 := by decide +kernel
  refine ⟨rank103 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free104_0 : TransitionSources.Free 2313 18 (bank104 3359) := by
  have left : TransitionArithmetic.value (TransitionSources.request 18 (bank104 3359)) 2313 = 83121997008960 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 18 (bank104 3359)) 2314 = 127516938336480 := by decide +kernel
  refine ⟨rank104 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free105_0 : TransitionSources.Free 2313 18 (bank105 3304) := by
  have left : TransitionArithmetic.value (TransitionSources.request 18 (bank105 3304)) 2313 = 87808678944120 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 18 (bank105 3304)) 2314 = 134552679281140 := by decide +kernel
  refine ⟨rank105 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free106_0 : TransitionSources.Free 2313 19 (bank106 3476) := by
  have left : TransitionArithmetic.value (TransitionSources.request 19 (bank106 3476)) 2313 = 97196449099914 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 19 (bank106 3476)) 2314 = 149558101298718 := by decide +kernel
  refine ⟨rank106 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide


theorem free108_0 : TransitionSources.Free 2313 21 (bank108 3859) := by
  have left : TransitionArithmetic.value (TransitionSources.request 21 (bank108 3859)) 2313 = 122789889827820 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 21 (bank108 3859)) 2314 = 189487867720060 := by decide +kernel
  refine ⟨rank108 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free108_1 : TransitionSources.Free 2313 30 (bank108 8100) := by
  have left : TransitionArithmetic.value (TransitionSources.request 30 (bank108 8100)) 2313 = 528960595737252 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 30 (bank108 8100)) 2314 = 822690989991926 := by decide +kernel
  refine ⟨rank108 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free109_0 : TransitionSources.Free 2313 20 (bank109 3631) := by
  have left : TransitionArithmetic.value (TransitionSources.request 20 (bank109 3631)) 2313 = 108787555687248 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 20 (bank109 3631)) 2314 = 168590367758704 := by decide +kernel
  refine ⟨rank109 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free10_0 : TransitionSources.Free 2313 1 (bank10 1603) := by
  have left : TransitionArithmetic.value (TransitionSources.request 1 (bank10 1603)) 2313 = 2809191580488 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 1 (bank10 1603)) 2314 = 3368417834074 := by decide +kernel
  refine ⟨rank10 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free110_0 : TransitionSources.Free 2313 21 (bank110 3824) := by
  have left : TransitionArithmetic.value (TransitionSources.request 21 (bank110 3824)) 2313 = 118140447789675 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 21 (bank110 3824)) 2314 = 186358026260025 := by decide +kernel
  refine ⟨rank110 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free111_0 : TransitionSources.Free 2313 20 (bank111 3583) := by
  have left : TransitionArithmetic.value (TransitionSources.request 20 (bank111 3583)) 2313 = 106190901669888 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 20 (bank111 3583)) 2314 = 168056081700864 := by decide +kernel
  refine ⟨rank111 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free112_0 : TransitionSources.Free 2313 20 (bank112 3547) := by
  have left : TransitionArithmetic.value (TransitionSources.request 20 (bank112 3547)) 2313 = 108572999760504 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 20 (bank112 3547)) 2314 = 172918665997428 := by decide +kernel
  refine ⟨rank112 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free113_0 : TransitionSources.Free 2313 21 (bank113 3716) := by
  have left : TransitionArithmetic.value (TransitionSources.request 21 (bank113 3716)) 2313 = 119773503346014 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 21 (bank113 3716)) 2314 = 190979598183192 := by decide +kernel
  refine ⟨rank113 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free114_0 : TransitionSources.Free 2313 21 (bank114 3710) := by
  have left : TransitionArithmetic.value (TransitionSources.request 21 (bank114 3710)) 2313 = 123770254086462 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 21 (bank114 3710)) 2314 = 195563405386956 := by decide +kernel
  refine ⟨rank114 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free115_0 : TransitionSources.Free 2313 20 (bank115 3521) := by
  have left : TransitionArithmetic.value (TransitionSources.request 20 (bank115 3521)) 2313 = 108086053920648 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 20 (bank115 3521)) 2314 = 173539124546268 := by decide +kernel
  refine ⟨rank115 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free116_0 : TransitionSources.Free 2313 20 (bank116 3482) := by
  have left : TransitionArithmetic.value (TransitionSources.request 20 (bank116 3482)) 2313 = 118888860038256 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 20 (bank116 3482)) 2314 = 188011184013198 := by decide +kernel
  refine ⟨rank116 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free116_1 : TransitionSources.Free 2313 21 (bank116 3644) := by
  have left : TransitionArithmetic.value (TransitionSources.request 21 (bank116 3644)) 2313 = 121952687693760 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 21 (bank116 3644)) 2314 = 197649996801705 := by decide +kernel
  refine ⟨rank116 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide


theorem free118_0 : TransitionSources.Free 2313 21 (bank118 3641) := by
  have left : TransitionArithmetic.value (TransitionSources.request 21 (bank118 3641)) 2313 = 123181196808411 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 21 (bank118 3641)) 2314 = 199595423953968 := by decide +kernel
  refine ⟨rank118 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free119_0 : TransitionSources.Free 2313 41 (bank119 41691) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank119 41691)) 2313 = 16211143708131316 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank119 41691)) 2314 = 26461924475149730 := by decide +kernel
  refine ⟨rank119 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free11_0 : TransitionSources.Free 2313 1 (bank11 1580) := by
  have left : TransitionArithmetic.value (TransitionSources.request 1 (bank11 1580)) 2313 = 2805155210901 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 1 (bank11 1580)) 2314 = 3362038885029 := by decide +kernel
  refine ⟨rank11 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free120_0 : TransitionSources.Free 2313 41 (bank120 36262) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank120 36262)) 2313 = 12252291184116744 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank120 36262)) 2314 = 20090088263902568 := by decide +kernel
  refine ⟨rank120 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free121_0 : TransitionSources.Free 2313 41 (bank121 32187) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank121 32187)) 2313 = 9857846281703238 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank121 32187)) 2314 = 16150689360995410 := by decide +kernel
  refine ⟨rank121 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free122_0 : TransitionSources.Free 2313 40 (bank122 24063) := by
  have left : TransitionArithmetic.value (TransitionSources.request 40 (bank122 24063)) 2313 = 5685073925308928 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 40 (bank122 24063)) 2314 = 9265365638633984 := by decide +kernel
  refine ⟨rank122 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free123_0 : TransitionSources.Free 2313 21 (bank123 3616) := by
  have left : TransitionArithmetic.value (TransitionSources.request 21 (bank123 3616)) 2313 = 125992905542604 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 21 (bank123 3616)) 2314 = 205136357676530 := by decide +kernel
  refine ⟨rank123 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free124_0 : TransitionSources.Free 2313 40 (bank124 22589) := by
  have left : TransitionArithmetic.value (TransitionSources.request 40 (bank124 22589)) 2313 = 5180964200603370 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 40 (bank124 22589)) 2314 = 8357064711233310 := by decide +kernel
  refine ⟨rank124 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free125_0 : TransitionSources.Free 2313 41 (bank125 29117) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank125 29117)) 2313 = 8254052488578960 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank125 29117)) 2314 = 13501734545406492 := by decide +kernel
  refine ⟨rank125 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free126_0 : TransitionSources.Free 2313 41 (bank126 26574) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank126 26574)) 2313 = 6875686378085700 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank126 26574)) 2314 = 11292950936742800 := by decide +kernel
  refine ⟨rank126 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free127_0 : TransitionSources.Free 2313 21 (bank127 3592) := by
  have left : TransitionArithmetic.value (TransitionSources.request 21 (bank127 3592)) 2313 = 133306707828060 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 21 (bank127 3592)) 2314 = 214358182550278 := by decide +kernel
  refine ⟨rank127 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free128_0 : TransitionSources.Free 2313 41 (bank128 25826) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank128 25826)) 2313 = 6561991765890870 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank128 25826)) 2314 = 10782920365670172 := by decide +kernel
  refine ⟨rank128 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free129_0 : TransitionSources.Free 2313 41 (bank129 24535) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank129 24535)) 2313 = 5993271707148384 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank129 24535)) 2314 = 9829665313687024 := by decide +kernel
  refine ⟨rank129 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free12_0 : TransitionSources.Free 2313 1 (bank12 1569) := by
  have left : TransitionArithmetic.value (TransitionSources.request 1 (bank12 1569)) 2313 = 2851456793260 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 1 (bank12 1569)) 2314 = 3406484656500 := by decide +kernel
  refine ⟨rank12 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free130_0 : TransitionSources.Free 2313 41 (bank130 22726) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank130 22726)) 2313 = 5089099791251484 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank130 22726)) 2314 = 8441779383249952 := by decide +kernel
  refine ⟨rank130 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free131_0 : TransitionSources.Free 2313 41 (bank131 21237) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank131 21237)) 2313 = 4435050772247046 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank131 21237)) 2314 = 7393188150201763 := by decide +kernel
  refine ⟨rank131 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide


theorem free136_0 : TransitionSources.Free 2313 40 (bank136 13749) := by
  have left : TransitionArithmetic.value (TransitionSources.request 40 (bank136 13749)) 2313 = 1913867431740000 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 40 (bank136 13749)) 2314 = 3255215478680000 := by decide +kernel
  refine ⟨rank136 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free137_0 : TransitionSources.Free 2313 21 (bank137 3540) := by
  have left : TransitionArithmetic.value (TransitionSources.request 21 (bank137 3540)) 2313 = 132996551015562 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 21 (bank137 3540)) 2314 = 223846242950565 := by decide +kernel
  refine ⟨rank137 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free138_0 : TransitionSources.Free 2313 23 (bank138 3813) := by
  have left : TransitionArithmetic.value (TransitionSources.request 23 (bank138 3813)) 2313 = 159737100431943 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 23 (bank138 3813)) 2314 = 269269010920799 := by decide +kernel
  refine ⟨rank138 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free139_0 : TransitionSources.Free 2313 30 (bank139 4862) := by
  have left : TransitionArithmetic.value (TransitionSources.request 30 (bank139 4862)) 2313 = 290137415367012 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 30 (bank139 4862)) 2314 = 519942652101288 := by decide +kernel
  refine ⟨rank139 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free13_0 : TransitionSources.Free 2313 1 (bank13 1553) := by
  have left : TransitionArithmetic.value (TransitionSources.request 1 (bank13 1553)) 2313 = 2768049384240 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 1 (bank13 1553)) 2314 = 3323604454170 := by decide +kernel
  refine ⟨rank13 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free140_0 : TransitionSources.Free 2313 25 (bank140 3997) := by
  have left : TransitionArithmetic.value (TransitionSources.request 25 (bank140 3997)) 2313 = 210743534978271 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 25 (bank140 3997)) 2314 = 366539123977390 := by decide +kernel
  refine ⟨rank140 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free144_0 : TransitionSources.Free 2313 30 (bank144 4704) := by
  have left : TransitionArithmetic.value (TransitionSources.request 30 (bank144 4704)) 2313 = 303599015807955 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 30 (bank144 4704)) 2314 = 553866487513365 := by decide +kernel
  refine ⟨rank144 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free145_0 : TransitionSources.Free 2313 41 (bank145 7920) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank145 7920)) 2313 = 852049100561196 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank145 7920)) 2314 = 1572029925122138 := by decide +kernel
  refine ⟨rank145 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide


theorem free147_0 : TransitionSources.Free 2313 40 (bank147 6388) := by
  have left : TransitionArithmetic.value (TransitionSources.request 40 (bank147 6388)) 2313 = 652631032422522 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 40 (bank147 6388)) 2314 = 1283120435207421 := by decide +kernel
  refine ⟨rank147 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free148_0 : TransitionSources.Free 2313 41 (bank148 6656) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank148 6656)) 2313 = 722886608188689 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank148 6656)) 2314 = 1409218078422861 := by decide +kernel
  refine ⟨rank148 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free149_0 : TransitionSources.Free 2313 40 (bank149 6281) := by
  have left : TransitionArithmetic.value (TransitionSources.request 40 (bank149 6281)) 2313 = 639764516477385 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 40 (bank149 6281)) 2314 = 1278000122794425 := by decide +kernel
  refine ⟨rank149 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free14_0 : TransitionSources.Free 2313 2 (bank14 1831) := by
  have left : TransitionArithmetic.value (TransitionSources.request 2 (bank14 1831)) 2313 = 4013251219584 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 2 (bank14 1831)) 2314 = 4838163324956 := by decide +kernel
  refine ⟨rank14 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free150_0 : TransitionSources.Free 2313 41 (bank150 6517) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank150 6517)) 2313 = 696209236234245 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank150 6517)) 2314 = 1390581399572395 := by decide +kernel
  refine ⟨rank150 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free151_0 : TransitionSources.Free 2313 40 (bank151 6174) := by
  have left : TransitionArithmetic.value (TransitionSources.request 40 (bank151 6174)) 2313 = 653671470461750 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 40 (bank151 6174)) 2314 = 1303947501873900 := by decide +kernel
  refine ⟨rank151 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free152_0 : TransitionSources.Free 2313 41 (bank152 6378) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank152 6378)) 2313 = 672660518040672 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank152 6378)) 2314 = 1377638514686986 := by decide +kernel
  refine ⟨rank152 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free153_0 : TransitionSources.Free 2313 41 (bank153 6368) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank153 6368)) 2313 = 678196816029843 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank153 6368)) 2314 = 1384909390465029 := by decide +kernel
  refine ⟨rank153 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free158_0 : TransitionSources.Free 2313 65 (bank158 51722) := by
  have left : TransitionArithmetic.value (TransitionSources.request 65 (bank158 51722)) 2313 = 48777823115144550 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 65 (bank158 51722)) 2314 = 98083957134090060 := by decide +kernel
  refine ⟨rank158 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free159_0 : TransitionSources.Free 2313 40 (bank159 6076) := by
  have left : TransitionArithmetic.value (TransitionSources.request 40 (bank159 6076)) 2313 = 628753852501704 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 40 (bank159 6076)) 2314 = 1295631553461352 := by decide +kernel
  refine ⟨rank159 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide


theorem free160_0 : TransitionSources.Free 2313 65 (bank160 43523) := by
  have left : TransitionArithmetic.value (TransitionSources.request 65 (bank160 43523)) 2313 = 32067342115188120 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 65 (bank160 43523)) 2314 = 67279153645861560 := by decide +kernel
  refine ⟨rank160 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free161_0 : TransitionSources.Free 2313 41 (bank161 6246) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank161 6246)) 2313 = 677429636482246 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank161 6246)) 2314 = 1400592373959048 := by decide +kernel
  refine ⟨rank161 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free162_0 : TransitionSources.Free 2313 65 (bank162 40650) := by
  have left : TransitionArithmetic.value (TransitionSources.request 65 (bank162 40650)) 2313 = 28458619515388530 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 65 (bank162 40650)) 2314 = 59572348106185720 := by decide +kernel
  refine ⟨rank162 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free164_0 : TransitionSources.Free 2313 41 (bank164 6138) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank164 6138)) 2313 = 703278339885730 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank164 6138)) 2314 = 1447307799604940 := by decide +kernel
  refine ⟨rank164 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free165_0 : TransitionSources.Free 2313 41 (bank165 6130) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank165 6130)) 2313 = 680028161996466 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank165 6130)) 2314 = 1426119200105926 := by decide +kernel
  refine ⟨rank165 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free166_0 : TransitionSources.Free 2313 41 (bank166 6058) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank166 6058)) 2313 = 733174664231322 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank166 6058)) 2314 = 1498871811768556 := by decide +kernel
  refine ⟨rank166 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free167_0 : TransitionSources.Free 2313 65 (bank167 24691) := by
  have left : TransitionArithmetic.value (TransitionSources.request 65 (bank167 24691)) 2313 = 10985887362645162 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 65 (bank167 24691)) 2314 = 23853279836398262 := by decide +kernel
  refine ⟨rank167 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free168_0 : TransitionSources.Free 2313 30 (bank168 4492) := by
  have left : TransitionArithmetic.value (TransitionSources.request 30 (bank168 4492)) 2313 = 425347881465564 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 30 (bank168 4492)) 2314 = 852501478549972 := by decide +kernel
  refine ⟨rank168 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free169_0 : TransitionSources.Free 2313 76 (bank169 292467) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank169 292467)) 2313 = 1624031146977585456 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank169 292467)) 2314 = 3690743505958344352 := by decide +kernel
  refine ⟨rank169 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free16_0 : TransitionSources.Free 2313 2 (bank16 1778) := by
  have left : TransitionArithmetic.value (TransitionSources.request 2 (bank16 1778)) 2313 = 4048741529898 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 2 (bank16 1778)) 2314 = 4870756186044 := by decide +kernel
  refine ⟨rank16 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free170_0 : TransitionSources.Free 2313 76 (bank170 227095) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank170 227095)) 2313 = 1065438704847179808 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank170 227095)) 2314 = 2320470307615420480 := by decide +kernel
  refine ⟨rank170 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free171_0 : TransitionSources.Free 2313 75 (bank171 201573) := by
  have left : TransitionArithmetic.value (TransitionSources.request 75 (bank171 201573)) 2313 = 831261218139445716 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 75 (bank171 201573)) 2314 = 1806942944864287573 := by decide +kernel
  refine ⟨rank171 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free172_0 : TransitionSources.Free 2313 75 (bank172 88577) := by
  have left : TransitionArithmetic.value (TransitionSources.request 75 (bank172 88577)) 2313 = 166421366097889392 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 75 (bank172 88577)) 2314 = 364264421860146276 := by decide +kernel
  refine ⟨rank172 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free173_0 : TransitionSources.Free 2313 76 (bank173 184768) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank173 184768)) 2313 = 648361995537160008 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank173 184768)) 2314 = 1487119985761580144 := by decide +kernel
  refine ⟨rank173 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free174_0 : TransitionSources.Free 2313 76 (bank174 148759) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank174 148759)) 2313 = 469645153761353760 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank174 148759)) 2314 = 1018495765073874440 := by decide +kernel
  refine ⟨rank174 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free175_0 : TransitionSources.Free 2313 76 (bank175 125592) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank175 125592)) 2313 = 305509238968561056 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank175 125592)) 2314 = 700315260210648108 := by decide +kernel
  refine ⟨rank175 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free176_0 : TransitionSources.Free 2313 76 (bank176 98699) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank176 98699)) 2313 = 194165218161847800 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank176 98699)) 2314 = 441280066107917400 := by decide +kernel
  refine ⟨rank176 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free177_0 : TransitionSources.Free 2313 76 (bank177 92547) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank177 92547)) 2313 = 173744455473760362 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank177 92547)) 2314 = 392617995661021026 := by decide +kernel
  refine ⟨rank177 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free178_0 : TransitionSources.Free 2313 76 (bank178 80371) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank178 80371)) 2313 = 131793930850182144 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank178 80371)) 2314 = 298722728167658328 := by decide +kernel
  refine ⟨rank178 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free179_0 : TransitionSources.Free 2313 76 (bank179 76613) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank179 76613)) 2313 = 121993116692214186 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank179 76613)) 2314 = 274796539404230838 := by decide +kernel
  refine ⟨rank179 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free17_0 : TransitionSources.Free 2313 2 (bank17 1760) := by
  have left : TransitionArithmetic.value (TransitionSources.request 2 (bank17 1760)) 2313 = 3924004077222 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 2 (bank17 1760)) 2314 = 4737382741596 := by decide +kernel
  refine ⟨rank17 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free180_0 : TransitionSources.Free 2313 76 (bank180 62680) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank180 62680)) 2313 = 80340448809758238 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank180 62680)) 2314 = 184675267226131956 := by decide +kernel
  refine ⟨rank180 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free181_0 : TransitionSources.Free 2313 76 (bank181 61748) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank181 61748)) 2313 = 80296944213304647 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank181 61748)) 2314 = 181792256979179691 := by decide +kernel
  refine ⟨rank181 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free182_0 : TransitionSources.Free 2313 76 (bank182 57760) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank182 57760)) 2313 = 66463822890761076 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank182 57760)) 2314 = 156312460452798903 := by decide +kernel
  refine ⟨rank182 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free183_0 : TransitionSources.Free 2313 76 (bank183 54742) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank183 54742)) 2313 = 64737017976103434 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank183 54742)) 2314 = 145986068653269884 := by decide +kernel
  refine ⟨rank183 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free184_0 : TransitionSources.Free 2313 76 (bank184 51224) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank184 51224)) 2313 = 53354889234297150 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank184 51224)) 2314 = 125308478763107700 := by decide +kernel
  refine ⟨rank184 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free185_0 : TransitionSources.Free 2313 76 (bank185 48641) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank185 48641)) 2313 = 47340440600054976 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank185 48641)) 2314 = 112802642221981338 := by decide +kernel
  refine ⟨rank185 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free186_0 : TransitionSources.Free 2313 76 (bank186 46700) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank186 46700)) 2313 = 45724985862653592 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank186 46700)) 2314 = 106315544665596249 := by decide +kernel
  refine ⟨rank186 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free187_0 : TransitionSources.Free 2313 75 (bank187 32183) := by
  have left : TransitionArithmetic.value (TransitionSources.request 75 (bank187 32183)) 2313 = 21811377868278912 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 75 (bank187 32183)) 2314 = 51858108490465296 := by decide +kernel
  refine ⟨rank187 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free188_0 : TransitionSources.Free 2313 76 (bank188 40375) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank188 40375)) 2313 = 33953968099873584 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank188 40375)) 2314 = 80696527971010868 := by decide +kernel
  refine ⟨rank188 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free189_0 : TransitionSources.Free 2313 76 (bank189 37687) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank189 37687)) 2313 = 30509313186993984 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank189 37687)) 2314 = 71763206795855568 := by decide +kernel
  refine ⟨rank189 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free18_0 : TransitionSources.Free 2313 2 (bank18 1703) := by
  have left : TransitionArithmetic.value (TransitionSources.request 2 (bank18 1703)) 2313 = 3893042059584 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 2 (bank18 1703)) 2314 = 4704699292152 := by decide +kernel
  refine ⟨rank18 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free190_0 : TransitionSources.Free 2313 76 (bank190 37026) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank190 37026)) 2313 = 29953833922126824 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank190 37026)) 2314 = 70055785505692276 := by decide +kernel
  refine ⟨rank190 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free191_0 : TransitionSources.Free 2313 76 (bank191 35220) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank191 35220)) 2313 = 27280672578823280 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank191 35220)) 2314 = 63956696373771525 := by decide +kernel
  refine ⟨rank191 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free198_0 : TransitionSources.Free 2313 65 (bank198 9780) := by
  have left : TransitionArithmetic.value (TransitionSources.request 65 (bank198 9780)) 2313 = 2657547022658481 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 65 (bank198 9780)) 2314 = 7116163751166850 := by decide +kernel
  refine ⟨rank198 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free199_0 : TransitionSources.Free 2313 65 (bank199 9241) := by
  have left : TransitionArithmetic.value (TransitionSources.request 65 (bank199 9241)) 2313 = 2524677701733216 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 65 (bank199 9241)) 2314 = 7185028796682048 := by decide +kernel
  refine ⟨rank199 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free19_0 : TransitionSources.Free 2313 2 (bank19 1656) := by
  have left : TransitionArithmetic.value (TransitionSources.request 2 (bank19 1656)) 2313 = 3774930245094 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 2 (bank19 1656)) 2314 = 4591833584778 := by decide +kernel
  refine ⟨rank19 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free1_0 : TransitionSources.Free 2313 0 (bank1 1559) := by
  have left : TransitionArithmetic.value (TransitionSources.request 0 (bank1 1559)) 2313 = 2116905953760 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 0 (bank1 1559)) 2314 = 2490028451040 := by decide +kernel
  refine ⟨rank1 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free206_0 : TransitionSources.Free 2313 65 (bank206 8864) := by
  have left : TransitionArithmetic.value (TransitionSources.request 65 (bank206 8864)) 2313 = 2549465975214495 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 65 (bank206 8864)) 2314 = 7563352287927735 := by decide +kernel
  refine ⟨rank206 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide


theorem free208_0 : TransitionSources.Free 2313 76 (bank208 11310) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank208 11310)) 2313 = 3655720937074932 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank208 11310)) 2314 = 12354573879638496 := by decide +kernel
  refine ⟨rank208 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free209_0 : TransitionSources.Free 2313 76 (bank209 11249) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank209 11249)) 2313 = 3629107610572500 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank209 11249)) 2314 = 12290915925984375 := by decide +kernel
  refine ⟨rank209 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free20_0 : TransitionSources.Free 2313 3 (bank20 1970) := by
  have left : TransitionArithmetic.value (TransitionSources.request 3 (bank20 1970)) 2313 = 5387005336158 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 3 (bank20 1970)) 2314 = 6565604115492 := by decide +kernel
  refine ⟨rank20 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free210_0 : TransitionSources.Free 2313 76 (bank210 11036) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank210 11036)) 2313 = 3729230095008834 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank210 11036)) 2314 = 12472671945033261 := by decide +kernel
  refine ⟨rank210 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free211_0 : TransitionSources.Free 2313 75 (bank211 10626) := by
  have left : TransitionArithmetic.value (TransitionSources.request 75 (bank211 10626)) 2313 = 3637387080090534 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 75 (bank211 10626)) 2314 = 12079983092071512 := by decide +kernel
  refine ⟨rank211 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free212_0 : TransitionSources.Free 2313 76 (bank212 10770) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank212 10770)) 2313 = 3475644733312236 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank212 10770)) 2314 = 12343714370352664 := by decide +kernel
  refine ⟨rank212 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free213_0 : TransitionSources.Free 2313 76 (bank213 10766) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank213 10766)) 2313 = 3496233588897114 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank213 10766)) 2314 = 12516282270699996 := by decide +kernel
  refine ⟨rank213 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free214_0 : TransitionSources.Free 2313 76 (bank214 10456) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank214 10456)) 2313 = 3640069352395314 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank214 10456)) 2314 = 12824325926407549 := by decide +kernel
  refine ⟨rank214 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free215_0 : TransitionSources.Free 2313 75 (bank215 10166) := by
  have left : TransitionArithmetic.value (TransitionSources.request 75 (bank215 10166)) 2313 = 3819975929130168 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 75 (bank215 10166)) 2314 = 12858246034787304 := by decide +kernel
  refine ⟨rank215 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free216_0 : TransitionSources.Free 2313 76 (bank216 10294) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank216 10294)) 2313 = 3537612980734320 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank216 10294)) 2314 = 12958766186258880 := by decide +kernel
  refine ⟨rank216 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free21_0 : TransitionSources.Free 2313 3 (bank21 1963) := by
  have left : TransitionArithmetic.value (TransitionSources.request 3 (bank21 1963)) 2313 = 5371750319850 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 3 (bank21 1963)) 2314 = 6553817687230 := by decide +kernel
  refine ⟨rank21 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free22_0 : TransitionSources.Free 2313 3 (bank22 1937) := by
  have left : TransitionArithmetic.value (TransitionSources.request 3 (bank22 1937)) 2313 = 5449915132887 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 3 (bank22 1937)) 2314 = 6626320855104 := by decide +kernel
  refine ⟨rank22 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free230_0 : TransitionSources.Free 2313 105 (bank230 14067) := by
  have left : TransitionArithmetic.value (TransitionSources.request 105 (bank230 14067)) 2313 = 7599184615405360 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 105 (bank230 14067)) 2314 = 45886384533355592 := by decide +kernel
  refine ⟨rank230 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free23_0 : TransitionSources.Free 2313 3 (bank23 1898) := by
  have left : TransitionArithmetic.value (TransitionSources.request 3 (bank23 1898)) 2313 = 5323693759632 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 3 (bank23 1898)) 2314 = 6485932721196 := by decide +kernel
  refine ⟨rank23 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free24_0 : TransitionSources.Free 2313 3 (bank24 1838) := by
  have left : TransitionArithmetic.value (TransitionSources.request 3 (bank24 1838)) 2313 = 5064701642712 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 3 (bank24 1838)) 2314 = 6221186319696 := by decide +kernel
  refine ⟨rank24 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free25_0 : TransitionSources.Free 2313 4 (bank25 2129) := by
  have left : TransitionArithmetic.value (TransitionSources.request 4 (bank25 2129)) 2313 = 7156619891460 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 4 (bank25 2129)) 2314 = 8800971193605 := by decide +kernel
  refine ⟨rank25 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free26_0 : TransitionSources.Free 2313 4 (bank26 2102) := by
  have left : TransitionArithmetic.value (TransitionSources.request 4 (bank26 2102)) 2313 = 7000762632786 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 4 (bank26 2102)) 2314 = 8649371363808 := by decide +kernel
  refine ⟨rank26 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide


theorem free28_0 : TransitionSources.Free 2313 4 (bank28 2005) := by
  have left : TransitionArithmetic.value (TransitionSources.request 4 (bank28 2005)) 2313 = 6767748555111 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 4 (bank28 2005)) 2314 = 8386546015893 := by decide +kernel
  refine ⟨rank28 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free29_0 : TransitionSources.Free 2313 4 (bank29 1976) := by
  have left : TransitionArithmetic.value (TransitionSources.request 4 (bank29 1976)) 2313 = 6878827728606 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 4 (bank29 1976)) 2314 = 8493328280541 := by decide +kernel
  refine ⟨rank29 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free2_0 : TransitionSources.Free 2313 0 (bank2 1529) := by
  have left : TransitionArithmetic.value (TransitionSources.request 0 (bank2 1529)) 2313 = 2092829548500 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 0 (bank2 1529)) 2314 = 2465275534470 := by decide +kernel
  refine ⟨rank2 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free30_0 : TransitionSources.Free 2313 4 (bank30 1953) := by
  have left : TransitionArithmetic.value (TransitionSources.request 4 (bank30 1953)) 2313 = 6807178914600 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 4 (bank30 1953)) 2314 = 8430451752680 := by decide +kernel
  refine ⟨rank30 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free30_1 : TransitionSources.Free 2313 5 (bank30 2315) := by
  have left : TransitionArithmetic.value (TransitionSources.request 5 (bank30 2315)) 2313 = 9549666899568 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 5 (bank30 2315)) 2314 = 11829923663952 := by decide +kernel
  refine ⟨rank30 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free31_0 : TransitionSources.Free 2313 4 (bank31 1925) := by
  have left : TransitionArithmetic.value (TransitionSources.request 4 (bank31 1925)) 2313 = 6726421859472 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 4 (bank31 1925)) 2314 = 8344605658176 := by decide +kernel
  refine ⟨rank31 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free31_1 : TransitionSources.Free 2313 5 (bank31 2263) := by
  have left : TransitionArithmetic.value (TransitionSources.request 5 (bank31 2263)) 2313 = 9086055487488 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 5 (bank31 2263)) 2314 = 11321773563264 := by decide +kernel
  refine ⟨rank31 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free32_0 : TransitionSources.Free 2313 5 (bank32 2243) := by
  have left : TransitionArithmetic.value (TransitionSources.request 5 (bank32 2243)) 2313 = 9234321695280 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 5 (bank32 2243)) 2314 = 11490296038320 := by decide +kernel
  refine ⟨rank32 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free33_0 : TransitionSources.Free 2313 4 (bank33 1882) := by
  have left : TransitionArithmetic.value (TransitionSources.request 4 (bank33 1882)) 2313 = 6519664507608 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 4 (bank33 1882)) 2314 = 8151595591384 := by decide +kernel
  refine ⟨rank33 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free33_1 : TransitionSources.Free 2313 5 (bank33 2191) := by
  have left : TransitionArithmetic.value (TransitionSources.request 5 (bank33 2191)) 2313 = 8852063346864 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 5 (bank33 2191)) 2314 = 11063381769472 := by decide +kernel
  refine ⟨rank33 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free34_0 : TransitionSources.Free 2313 5 (bank34 2131) := by
  have left : TransitionArithmetic.value (TransitionSources.request 5 (bank34 2131)) 2313 = 8777477532096 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 5 (bank34 2131)) 2314 = 10982819783988 := by decide +kernel
  refine ⟨rank34 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free35_0 : TransitionSources.Free 2313 5 (bank35 2061) := by
  have left : TransitionArithmetic.value (TransitionSources.request 5 (bank35 2061)) 2313 = 8571466104960 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 5 (bank35 2061)) 2314 = 10779580291000 := by decide +kernel
  refine ⟨rank35 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free36_0 : TransitionSources.Free 2313 5 (bank36 2062) := by
  have left : TransitionArithmetic.value (TransitionSources.request 5 (bank36 2062)) 2313 = 8674407671166 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 5 (bank36 2062)) 2314 = 10903947855884 := by decide +kernel
  refine ⟨rank36 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free37_0 : TransitionSources.Free 2313 5 (bank37 2039) := by
  have left : TransitionArithmetic.value (TransitionSources.request 5 (bank37 2039)) 2313 = 8647156955160 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 5 (bank37 2039)) 2314 = 10866587052360 := by decide +kernel
  refine ⟨rank37 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free38_0 : TransitionSources.Free 2313 6 (bank38 2327) := by
  have left : TransitionArithmetic.value (TransitionSources.request 6 (bank38 2327)) 2313 = 11456232987840 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 6 (bank38 2327)) 2314 = 14416548568656 := by decide +kernel
  refine ⟨rank38 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free39_0 : TransitionSources.Free 2313 5 (bank39 1983) := by
  have left : TransitionArithmetic.value (TransitionSources.request 5 (bank39 1983)) 2313 = 8659133859328 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 5 (bank39 1983)) 2314 = 10901078027424 := by decide +kernel
  refine ⟨rank39 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free3_0 : TransitionSources.Free 2313 0 (bank3 1490) := by
  have left : TransitionArithmetic.value (TransitionSources.request 0 (bank3 1490)) 2313 = 2036955199776 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 0 (bank3 1490)) 2314 = 2404879494780 := by decide +kernel
  refine ⟨rank3 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free40_0 : TransitionSources.Free 2313 6 (bank40 2218) := by
  have left : TransitionArithmetic.value (TransitionSources.request 6 (bank40 2218)) 2313 = 11106916464924 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 6 (bank40 2218)) 2314 = 14052108805882 := by decide +kernel
  refine ⟨rank40 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free41_0 : TransitionSources.Free 2313 8 (bank41 2989) := by
  have left : TransitionArithmetic.value (TransitionSources.request 8 (bank41 2989)) 2313 = 20170512308115 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 8 (bank41 2989)) 2314 = 25689261300625 := by decide +kernel
  refine ⟨rank41 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free42_0 : TransitionSources.Free 2313 6 (bank42 2171) := by
  have left : TransitionArithmetic.value (TransitionSources.request 6 (bank42 2171)) 2313 = 11104013534394 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 6 (bank42 2171)) 2314 = 14065433719722 := by decide +kernel
  refine ⟨rank42 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free42_1 : TransitionSources.Free 2313 7 (bank42 2497) := by
  have left : TransitionArithmetic.value (TransitionSources.request 7 (bank42 2497)) 2313 = 14237839857351 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 7 (bank42 2497)) 2314 = 18154516030233 := by decide +kernel
  refine ⟨rank42 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free42_2 : TransitionSources.Free 2313 10 (bank42 4552) := by
  have left : TransitionArithmetic.value (TransitionSources.request 10 (bank42 4552)) 2313 = 47278543166811 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 10 (bank42 4552)) 2314 = 60287709794763 := by decide +kernel
  refine ⟨rank42 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free43_0 : TransitionSources.Free 2313 6 (bank43 2152) := by
  have left : TransitionArithmetic.value (TransitionSources.request 6 (bank43 2152)) 2313 = 10861490402466 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 6 (bank43 2152)) 2314 = 13838920928063 := by decide +kernel
  refine ⟨rank43 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free44_0 : TransitionSources.Free 2313 7 (bank44 2409) := by
  have left : TransitionArithmetic.value (TransitionSources.request 7 (bank44 2409)) 2313 = 13879805629680 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 7 (bank44 2409)) 2314 = 17760545094260 := by decide +kernel
  refine ⟨rank44 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free45_0 : TransitionSources.Free 2313 7 (bank45 2316) := by
  have left : TransitionArithmetic.value (TransitionSources.request 7 (bank45 2316)) 2313 = 13892149334742 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 7 (bank45 2316)) 2314 = 17798146201626 := by decide +kernel
  refine ⟨rank45 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free46_0 : TransitionSources.Free 2313 7 (bank46 2247) := by
  have left : TransitionArithmetic.value (TransitionSources.request 7 (bank46 2247)) 2313 = 13741177956208 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 7 (bank46 2247)) 2314 = 17699335960072 := by decide +kernel
  refine ⟨rank46 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free47_0 : TransitionSources.Free 2313 10 (bank47 3362) := by
  have left : TransitionArithmetic.value (TransitionSources.request 10 (bank47 3362)) 2313 = 30392497857942 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 10 (bank47 3362)) 2314 = 39454358822496 := by decide +kernel
  refine ⟨rank47 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free48_0 : TransitionSources.Free 2313 8 (bank48 2482) := by
  have left : TransitionArithmetic.value (TransitionSources.request 8 (bank48 2482)) 2313 = 16892239561002 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 8 (bank48 2482)) 2314 = 21938236552076 := by decide +kernel
  refine ⟨rank48 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free49_0 : TransitionSources.Free 2313 9 (bank49 2815) := by
  have left : TransitionArithmetic.value (TransitionSources.request 9 (bank49 2815)) 2313 = 21741253231104 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 9 (bank49 2815)) 2314 = 28326006162432 := by decide +kernel
  refine ⟨rank49 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free4_0 : TransitionSources.Free 2313 0 (bank4 1470) := by
  have left : TransitionArithmetic.value (TransitionSources.request 0 (bank4 1470)) 2313 = 2013748959522 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 0 (bank4 1470)) 2314 = 2380486885044 := by decide +kernel
  refine ⟨rank4 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free50_0 : TransitionSources.Free 2313 8 (bank50 2450) := by
  have left : TransitionArithmetic.value (TransitionSources.request 8 (bank50 2450)) 2313 = 16801464930252 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 8 (bank50 2450)) 2314 = 21866261879676 := by decide +kernel
  refine ⟨rank50 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free51_0 : TransitionSources.Free 2313 9 (bank51 2810) := by
  have left : TransitionArithmetic.value (TransitionSources.request 9 (bank51 2810)) 2313 = 21939509511234 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 9 (bank51 2810)) 2314 = 28548983615472 := by decide +kernel
  refine ⟨rank51 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free52_0 : TransitionSources.Free 2313 10 (bank52 2900) := by
  have left : TransitionArithmetic.value (TransitionSources.request 10 (bank52 2900)) 2313 = 26306815058976 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 10 (bank52 2900)) 2314 = 34524160366368 := by decide +kernel
  refine ⟨rank52 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free53_0 : TransitionSources.Free 2313 10 (bank53 2871) := by
  have left : TransitionArithmetic.value (TransitionSources.request 10 (bank53 2871)) 2313 = 25698739267896 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 10 (bank53 2871)) 2314 = 33927054366608 := by decide +kernel
  refine ⟨rank53 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free54_0 : TransitionSources.Free 2313 10 (bank54 2755) := by
  have left : TransitionArithmetic.value (TransitionSources.request 10 (bank54 2755)) 2313 = 24568673066964 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 10 (bank54 2755)) 2314 = 32772254149336 := by decide +kernel
  refine ⟨rank54 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free55_0 : TransitionSources.Free 2313 9 (bank55 2427) := by
  have left : TransitionArithmetic.value (TransitionSources.request 9 (bank55 2427)) 2313 = 20660183106360 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 9 (bank55 2427)) 2314 = 27376669694640 := by decide +kernel
  refine ⟨rank55 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free56_0 : TransitionSources.Free 2313 10 (bank56 2591) := by
  have left : TransitionArithmetic.value (TransitionSources.request 10 (bank56 2591)) 2313 = 24543170014464 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 10 (bank56 2591)) 2314 = 32913517957632 := by decide +kernel
  refine ⟨rank56 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free57_0 : TransitionSources.Free 2313 11 (bank57 2831) := by
  have left : TransitionArithmetic.value (TransitionSources.request 11 (bank57 2831)) 2313 = 29621405285064 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 11 (bank57 2831)) 2314 = 39938273072928 := by decide +kernel
  refine ⟨rank57 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free58_0 : TransitionSources.Free 2313 10 (bank58 2557) := by
  have left : TransitionArithmetic.value (TransitionSources.request 10 (bank58 2557)) 2313 = 24354214933488 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 10 (bank58 2557)) 2314 = 32819637499025 := by decide +kernel
  refine ⟨rank58 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free5_0 : TransitionSources.Free 2313 0 (bank5 1462) := by
  have left : TransitionArithmetic.value (TransitionSources.request 0 (bank5 1462)) 2313 = 1969857084426 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 0 (bank5 1462)) 2314 = 2336949828752 := by decide +kernel
  refine ⟨rank5 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free61_0 : TransitionSources.Free 2313 10 (bank61 2536) := by
  have left : TransitionArithmetic.value (TransitionSources.request 10 (bank61 2536)) 2313 = 25308944715294 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 10 (bank61 2536)) 2314 = 33903610636072 := by decide +kernel
  refine ⟨rank61 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free62_0 : TransitionSources.Free 2313 14 (bank62 3617) := by
  have left : TransitionArithmetic.value (TransitionSources.request 14 (bank62 3617)) 2313 = 52959740634288 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 14 (bank62 3617)) 2314 = 72566444384289 := by decide +kernel
  refine ⟨rank62 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free63_0 : TransitionSources.Free 2313 12 (bank63 2899) := by
  have left : TransitionArithmetic.value (TransitionSources.request 12 (bank63 2899)) 2313 = 34925694746400 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 12 (bank63 2899)) 2314 = 47815117960450 := by decide +kernel
  refine ⟨rank63 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free64_0 : TransitionSources.Free 2313 14 (bank64 3514) := by
  have left : TransitionArithmetic.value (TransitionSources.request 14 (bank64 3514)) 2313 = 51971603216490 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 14 (bank64 3514)) 2314 = 71468830991970 := by decide +kernel
  refine ⟨rank64 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free65_0 : TransitionSources.Free 2313 15 (bank65 3612) := by
  have left : TransitionArithmetic.value (TransitionSources.request 15 (bank65 3612)) 2313 = 60002985021312 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 15 (bank65 3612)) 2314 = 83228843676056 := by decide +kernel
  refine ⟨rank65 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free66_0 : TransitionSources.Free 2313 15 (bank66 3528) := by
  have left : TransitionArithmetic.value (TransitionSources.request 15 (bank66 3528)) 2313 = 57066443650236 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 15 (bank66 3528)) 2314 = 80098945157408 := by decide +kernel
  refine ⟨rank66 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free67_0 : TransitionSources.Free 2313 16 (bank67 3891) := by
  have left : TransitionArithmetic.value (TransitionSources.request 16 (bank67 3891)) 2313 = 72012856033440 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 16 (bank67 3891)) 2314 = 100360775039924 := by decide +kernel
  refine ⟨rank67 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free68_0 : TransitionSources.Free 2313 14 (bank68 3168) := by
  have left : TransitionArithmetic.value (TransitionSources.request 14 (bank68 3168)) 2313 = 48600670717890 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 14 (bank68 3168)) 2314 = 67798845614120 := by decide +kernel
  refine ⟨rank68 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free69_0 : TransitionSources.Free 2313 18 (bank69 4787) := by
  have left : TransitionArithmetic.value (TransitionSources.request 18 (bank69 4787)) 2313 = 112487342704128 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 18 (bank69 4787)) 2314 = 157615888308606 := by decide +kernel
  refine ⟨rank69 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free6_0 : TransitionSources.Free 2313 0 (bank6 1414) := by
  have left : TransitionArithmetic.value (TransitionSources.request 0 (bank6 1414)) 2313 = 1959644769060 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 0 (bank6 1414)) 2314 = 2324854384280 := by decide +kernel
  refine ⟨rank6 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free70_0 : TransitionSources.Free 2313 15 (bank70 3511) := by
  have left : TransitionArithmetic.value (TransitionSources.request 15 (bank70 3511)) 2313 = 58746367591488 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 15 (bank70 3511)) 2314 = 82338255504864 := by decide +kernel
  refine ⟨rank70 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free71_0 : TransitionSources.Free 2313 12 (bank71 2671) := by
  have left : TransitionArithmetic.value (TransitionSources.request 12 (bank71 2671)) 2313 = 34557072829272 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 12 (bank71 2671)) 2314 = 48825598815728 := by decide +kernel
  refine ⟨rank71 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free72_0 : TransitionSources.Free 2313 13 (bank72 2841) := by
  have left : TransitionArithmetic.value (TransitionSources.request 13 (bank72 2841)) 2313 = 40568071674018 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 13 (bank72 2841)) 2314 = 57409090324642 := by decide +kernel
  refine ⟨rank72 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free73_0 : TransitionSources.Free 2313 20 (bank73 5660) := by
  have left : TransitionArithmetic.value (TransitionSources.request 20 (bank73 5660)) 2313 = 160321249616652 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 20 (bank73 5660)) 2314 = 228517281679626 := by decide +kernel
  refine ⟨rank73 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free74_0 : TransitionSources.Free 2313 13 (bank74 2818) := by
  have left : TransitionArithmetic.value (TransitionSources.request 13 (bank74 2818)) 2313 = 41922919160448 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 13 (bank74 2818)) 2314 = 59027850126294 := by decide +kernel
  refine ⟨rank74 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free74_1 : TransitionSources.Free 2313 16 (bank74 3583) := by
  have left : TransitionArithmetic.value (TransitionSources.request 16 (bank74 3583)) 2313 = 66206056777728 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 16 (bank74 3583)) 2314 = 93851512790784 := by decide +kernel
  refine ⟨rank74 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free74_2 : TransitionSources.Free 2313 21 (bank74 6544) := by
  have left : TransitionArithmetic.value (TransitionSources.request 21 (bank74 6544)) 2313 = 218614240854240 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 21 (bank74 6544)) 2314 = 310796611424145 := by decide +kernel
  refine ⟨rank74 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free75_0 : TransitionSources.Free 2313 20 (bank75 5459) := by
  have left : TransitionArithmetic.value (TransitionSources.request 20 (bank75 5459)) 2313 = 152965687394520 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 20 (bank75 5459)) 2314 = 218437655891910 := by decide +kernel
  refine ⟨rank75 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free76_0 : TransitionSources.Free 2313 18 (bank76 4276) := by
  have left : TransitionArithmetic.value (TransitionSources.request 18 (bank76 4276)) 2313 = 96926756861025 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 18 (bank76 4276)) 2314 = 137553739536395 := by decide +kernel
  refine ⟨rank76 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free77_0 : TransitionSources.Free 2313 20 (bank77 5503) := by
  have left : TransitionArithmetic.value (TransitionSources.request 20 (bank77 5503)) 2313 = 159157171600128 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 20 (bank77 5503)) 2314 = 226840618678784 := by decide +kernel
  refine ⟨rank77 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide


theorem free81_0 : TransitionSources.Free 2313 20 (bank81 5502) := by
  have left : TransitionArithmetic.value (TransitionSources.request 20 (bank81 5502)) 2313 = 160071797273718 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 20 (bank81 5502)) 2314 = 228110369757500 := by decide +kernel
  refine ⟨rank81 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free82_0 : TransitionSources.Free 2313 14 (bank82 2965) := by
  have left : TransitionArithmetic.value (TransitionSources.request 14 (bank82 2965)) 2313 = 47282462792424 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 14 (bank82 2965)) 2314 = 67740246808849 := by decide +kernel
  refine ⟨rank82 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free83_0 : TransitionSources.Free 2313 13 (bank83 2752) := by
  have left : TransitionArithmetic.value (TransitionSources.request 13 (bank83 2752)) 2313 = 43447315436334 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 13 (bank83 2752)) 2314 = 61803701965964 := by decide +kernel
  refine ⟨rank83 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free83_1 : TransitionSources.Free 2313 21 (bank83 5597) := by
  have left : TransitionArithmetic.value (TransitionSources.request 21 (bank83 5597)) 2313 = 171985588715484 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 21 (bank83 5597)) 2314 = 247868072410104 := by decide +kernel
  refine ⟨rank83 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free84_0 : TransitionSources.Free 2313 21 (bank84 5564) := by
  have left : TransitionArithmetic.value (TransitionSources.request 21 (bank84 5564)) 2313 = 170102387218890 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 21 (bank84 5564)) 2314 = 245464229313240 := by decide +kernel
  refine ⟨rank84 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free85_0 : TransitionSources.Free 2313 14 (bank85 2903) := by
  have left : TransitionArithmetic.value (TransitionSources.request 14 (bank85 2903)) 2313 = 48700305845532 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 14 (bank85 2903)) 2314 = 70078855044396 := by decide +kernel
  refine ⟨rank85 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free86_0 : TransitionSources.Free 2313 18 (bank86 3897) := by
  have left : TransitionArithmetic.value (TransitionSources.request 18 (bank86 3897)) 2313 = 86051537347824 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 18 (bank86 3897)) 2314 = 125123355014582 := by decide +kernel
  refine ⟨rank86 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free86_1 : TransitionSources.Free 2313 20 (bank86 4712) := by
  have left : TransitionArithmetic.value (TransitionSources.request 20 (bank86 4712)) 2313 = 126975790105434 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 20 (bank86 4712)) 2314 = 184092010069062 := by decide +kernel
  refine ⟨rank86 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free87_0 : TransitionSources.Free 2313 18 (bank87 3887) := by
  have left : TransitionArithmetic.value (TransitionSources.request 18 (bank87 3887)) 2313 = 87379259688288 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 18 (bank87 3887)) 2314 = 126674214610320 := by decide +kernel
  refine ⟨rank87 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free87_1 : TransitionSources.Free 2313 20 (bank87 4698) := by
  have left : TransitionArithmetic.value (TransitionSources.request 20 (bank87 4698)) 2313 = 127382103991950 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 20 (bank87 4698)) 2314 = 184777240427000 := by decide +kernel
  refine ⟨rank87 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free88_0 : TransitionSources.Free 2313 14 (bank88 2848) := by
  have left : TransitionArithmetic.value (TransitionSources.request 14 (bank88 2848)) 2313 = 51171513187410 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 14 (bank88 2848)) 2314 = 73861325839455 := by decide +kernel
  refine ⟨rank88 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free89_0 : TransitionSources.Free 2313 18 (bank89 3732) := by
  have left : TransitionArithmetic.value (TransitionSources.request 18 (bank89 3732)) 2313 = 84335040610086 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 18 (bank89 3732)) 2314 = 123656006027310 := by decide +kernel
  refine ⟨rank89 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free89_1 : TransitionSources.Free 2313 21 (bank89 4866) := by
  have left : TransitionArithmetic.value (TransitionSources.request 21 (bank89 4866)) 2313 = 144917579111376 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 21 (bank89 4866)) 2314 = 211753232423124 := by decide +kernel
  refine ⟨rank89 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free89_2 : TransitionSources.Free 2313 25 (bank89 8176) := by
  have left : TransitionArithmetic.value (TransitionSources.request 25 (bank89 8176)) 2313 = 405403833686670 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 25 (bank89 8176)) 2314 = 594043830787706 := by decide +kernel
  refine ⟨rank89 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free8_0 : TransitionSources.Free 2313 1 (bank8 1694) := by
  have left : TransitionArithmetic.value (TransitionSources.request 1 (bank8 1694)) 2313 = 2959005942900 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 1 (bank8 1694)) 2314 = 3521986083720 := by decide +kernel
  refine ⟨rank8 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free90_0 : TransitionSources.Free 2313 18 (bank90 3666) := by
  have left : TransitionArithmetic.value (TransitionSources.request 18 (bank90 3666)) 2313 = 84072108636886 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 18 (bank90 3666)) 2314 = 123701216714258 := by decide +kernel
  refine ⟨rank90 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free91_0 : TransitionSources.Free 2313 20 (bank91 4262) := by
  have left : TransitionArithmetic.value (TransitionSources.request 20 (bank91 4262)) 2313 = 118816702912908 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 20 (bank91 4262)) 2314 = 173679541104888 := by decide +kernel
  refine ⟨rank91 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free92_0 : TransitionSources.Free 2313 23 (bank92 5432) := by
  have left : TransitionArithmetic.value (TransitionSources.request 23 (bank92 5432)) 2313 = 191984434987572 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 23 (bank92 5432)) 2314 = 285650364156456 := by decide +kernel
  refine ⟨rank92 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free93_0 : TransitionSources.Free 2313 15 (bank93 2947) := by
  have left : TransitionArithmetic.value (TransitionSources.request 15 (bank93 2947)) 2313 = 59280868994490 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 15 (bank93 2947)) 2314 = 87775934600442 := by decide +kernel
  refine ⟨rank93 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free94_0 : TransitionSources.Free 2313 30 (bank94 16634) := by
  have left : TransitionArithmetic.value (TransitionSources.request 30 (bank94 16634)) 2313 = 1814598815379030 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 30 (bank94 16634)) 2314 = 2725323194518440 := by decide +kernel
  refine ⟨rank94 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free95_0 : TransitionSources.Free 2313 16 (bank95 3103) := by
  have left : TransitionArithmetic.value (TransitionSources.request 16 (bank95 3103)) 2313 = 64338053408640 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 16 (bank95 3103)) 2314 = 96368485861120 := by decide +kernel
  refine ⟨rank95 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free96_0 : TransitionSources.Free 2313 17 (bank96 3290) := by
  have left : TransitionArithmetic.value (TransitionSources.request 17 (bank96 3290)) 2313 = 74087104927374 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 17 (bank96 3290)) 2314 = 110249268711780 := by decide +kernel
  refine ⟨rank96 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free97_0 : TransitionSources.Free 2313 17 (bank97 3273) := by
  have left : TransitionArithmetic.value (TransitionSources.request 17 (bank97 3273)) 2313 = 75455850904376 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 17 (bank97 3273)) 2314 = 112074878567628 := by decide +kernel
  refine ⟨rank97 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free98_0 : TransitionSources.Free 2313 17 (bank98 3253) := by
  have left : TransitionArithmetic.value (TransitionSources.request 17 (bank98 3253)) 2313 = 74010488032926 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 17 (bank98 3253)) 2314 = 111172807529913 := by decide +kernel
  refine ⟨rank98 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free99_0 : TransitionSources.Free 2313 17 (bank99 3235) := by
  have left : TransitionArithmetic.value (TransitionSources.request 17 (bank99 3235)) 2313 = 73608044081904 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 17 (bank99 3235)) 2314 = 111357641949424 := by decide +kernel
  refine ⟨rank99 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide

theorem free9_0 : TransitionSources.Free 2313 1 (bank9 1624) := by
  have left : TransitionArithmetic.value (TransitionSources.request 1 (bank9 1624)) 2313 = 2867290598250 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 1 (bank9 1624)) 2314 = 3422382445625 := by decide +kernel
  refine ⟨rank9 _,by decide,by decide,by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
end Research6969.TransitionBanks

end Research6970.Height2313

end ZMerged_R6970Height2313Free

section ZMerged_R6970Height2313Helper
set_option Elab.async false

namespace Research6970.Height2313

open _root_.Lower6960 _root_.Research6969

section Z6969Source0597
set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
namespace Lower6960.Prefix6969Helper
open Research6969.TransitionArithmetic (value value_eq)
open Research6966.FarSourceArithmetic (Request)
open _root_.Research6969.TransitionBanks (bank154 rank154)
open HelperSource
open Finset Polynomial
open K1_14 (FX L Jet)
open K1_14_1 (PoleData CRTLift evaluated evaluated_mono evaluated_shape)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (seedDegree jetDegree jetDegree_le)
open P1_7 (Bank debit)
abbrev bankAt (u : ℕ) : Bank := bank154 u
abbrev helperBank := bankAt 10281

theorem checked (u : ℕ) : P3_7_1.BankOK (bankAt u) := rank154 u

theorem helper_bank_checked : P3_7_1.BankOK helperBank := checked 10281

inductive HelperTest where
  | twoSlopes | seedBoundary | mixedBoundary | jetBoundary
def HelperTest.slope : HelperTest → ℕ
  | .twoSlopes => 2
  | _ => 1
def HelperTest.excess : HelperTest → ℕ
  | .mixedBoundary => 1
  | .jetBoundary => 7
  | _ => 0
def HelperTest.seed : HelperTest → ℕ
  | .seedBoundary => 57
  | .mixedBoundary => 57
  | _ => 1
abbrev HelperTest.cap : HelperTest → ℕ
  | .twoSlopes | .jetBoundary => 10281
  | .seedBoundary => 6300
  | .mixedBoundary => 8000

private def helperRequest (test : HelperTest) : Request :=
  ⟨bankAt test.cap, 10, test.slope, test.excess, test.seed⟩

private abbrev compressedSurplus (h : ℕ) (test : HelperTest) : ℤ :=
  value (helperRequest test) h

private theorem compressedSurplus_eq (h : ℕ) (test : HelperTest) (hi : h ≤ 2313) :
    compressedSurplus h test = surplus (bankAt test.cap) 179730 h 10 test.slope test.excess test.seed :=
  value_eq (helperRequest test) h (by cases test <;> decide)
    (by change 170 < 131071 - h; omega)

private theorem twoSlopes_first : compressedSurplus 2305 .twoSlopes = 20382885092284 := by decide +kernel
private theorem twoSlopes_next : compressedSurplus 2306 .twoSlopes = 1844255147446283 := by decide +kernel
private theorem seedBoundary_first : compressedSurplus 2305 .seedBoundary = 15708932619573 := by decide +kernel
private theorem seedBoundary_next : compressedSurplus 2306 .seedBoundary = 700700872716082 := by decide +kernel
private theorem mixedBoundary_first : compressedSurplus 2305 .mixedBoundary = 22147520915115708 := by decide +kernel
private theorem mixedBoundary_next : compressedSurplus 2306 .mixedBoundary = 23261558112651117 := by decide +kernel
private theorem jetBoundary_first : compressedSurplus 2305 .jetBoundary = 93734560775287234 := by decide +kernel
private theorem jetBoundary_next : compressedSurplus 2306 .jetBoundary = 95599089947788823 := by decide +kernel

theorem helper_surplus (test : HelperTest) {h : ℕ} (lo : 2305≤h) (hi : h≤33755) :
    debit h (bankAt test.cap) < gain (bankAt test.cap).shape 179730 h 10 test.slope test.excess test.seed := by
  apply surplus_positive _ _ 2305 _ _ _ _ _ lo (by omega)
  · rw [← compressedSurplus_eq _ _ (by decide)]
    cases test
    · rw [twoSlopes_first]; decide
    · rw [seedBoundary_first]; decide
    · rw [mixedBoundary_first]; decide
    · rw [jetBoundary_first]; decide
  · change surplus (bankAt test.cap) 179730 2305 10 test.slope test.excess test.seed ≤
      surplus (bankAt test.cap) 179730 2306 10 test.slope test.excess test.seed
    rw [← compressedSurplus_eq 2305 test (by decide), ← compressedSurplus_eq 2306 test (by decide)]
    cases test
    · rw [twoSlopes_first, twoSlopes_next]; decide
    · rw [seedBoundary_first, seedBoundary_next]; decide
    · rw [mixedBoundary_first, mixedBoundary_next]; decide
    · rw [jetBoundary_first, jetBoundary_next]; decide
theorem helper_width {h : ℕ} (lo : 2305≤h) (hi : h≤33755) :
    WidthGuard helperBank 179730 h 10 :=
  width_at_height _ _ 2305 _ _ lo (by omega) (by decide) (by unfold WidthGuard; decide +kernel)
def helperCutoff (h : ℕ) : ℕ := cutoffCount helperBank.shape 179730 h 10-1
theorem helper_avoids {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2305≤h) (hi : h≤33755) (test : HelperTest) {G : Jet} (irr : Irreducible G)
    (seeded : UsesSeed G) (slope : test.slope≤G.natDegree) (seed : test.seed≤seedDegree G)
    (excess : G.natDegree+test.excess≤jetDegree G) :
    ∃ Q ∈ evaluated Crt word helperBank.shape (helperCutoff h), ¬ G∣Q := by
  obtain ⟨Q,inside,avoids⟩ := crt_avoiding_row Crt word (bankAt test.cap) 179730 10 test.slope test.excess test.seed
    (by omega) (by omega) (by cases test <;> decide)
    (checked test.cap).nodes (checked test.cap).moment.1 (checked test.cap).moment.2
    (by cases test <;> decide) (helper_width lo hi) (helper_surplus test lo hi) irr seeded slope seed excess
  exact ⟨Q, K1_14_1.evaluated_mono Crt word (s:=(bankAt test.cap).shape) (s':=helperBank.shape)
    rfl rfl rfl (by cases test <;> decide) le_rfl inside, avoids⟩
theorem helper_nonzero {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2305≤h) (hi : h≤33755) :
    ∃ P ∈ evaluated Crt word helperBank.shape (helperCutoff h), P≠0 := by
  have sup := crt_supply Crt word helperBank 179730 10 2 0 1 (by omega) (by omega) (by decide)
    helper_bank_checked.nodes helper_bank_checked.moment.1 helper_bank_checked.moment.2
    (helper_width lo hi) (helper_surplus .twoSlopes lo hi)
  exact nonzero_of_supply Crt word helperBank.shape _ (lt_of_le_of_lt (Nat.zero_le _) sup)
private theorem shape_lower_bound {G : Jet} (nz : G≠0) : G.natDegree≤jetDegree G := by
  have coeff : ((G.coeff G.natDegree).coeff G.leadingCoeff.natDegree) ≠ 0 := by
    rw [coeff_natDegree,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz)
  have cap := (jetDegree_le G _).1 le_rfl _ _ coeff
  omega
theorem helper_common_caps {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2305≤h) (hi : h≤33755) {G : Jet} (irr : Irreducible G)
    (seeded : UsesSeed G) (slope : 0<G.natDegree)
    (common : ∀ Q ∈ evaluated Crt word helperBank.shape (helperCutoff h), G∣Q) :
    G.natDegree=1 ∧ 1≤jetDegree G ∧ jetDegree G≤7 ∧
      1≤seedDegree G ∧ seedDegree G≤56 ∧ (2≤jetDegree G → seedDegree G≤56) := by
  have sb : 1≤seedDegree G := by
    obtain ⟨j,i,hs⟩ := seeded
    have ge := (K1_14_2_2_2_1.seedDegree_le G _).1 le_rfl j i
    omega
  have jb := shape_lower_bound irr.ne_zero
  have not_test (test : HelperTest) (a : test.slope≤G.natDegree)
      (b : test.seed≤seedDegree G) (c : G.natDegree+test.excess≤jetDegree G) : False := by
    obtain ⟨Q,hQ,avoid⟩ := helper_avoids Crt word lo hi test irr seeded a b c
    exact avoid (common Q hQ)
  have linear : G.natDegree=1 := by
    by_contra! bad
    exact not_test .twoSlopes (by change 2≤G.natDegree; omega) sb (by simpa [HelperTest.excess] using jb)
  refine ⟨linear, by omega, ?_, sb, ?_, ?_⟩
  · by_contra! bad
    exact not_test .jetBoundary (by change 1≤G.natDegree; omega) sb
      (by change G.natDegree+7≤jetDegree G; omega)
  · by_contra! bad
    exact not_test .seedBoundary (by change 1≤G.natDegree; omega) (by change 57≤seedDegree G; omega)
      (by simpa [HelperTest.excess] using jb)
  · intro j
    by_contra! bad
    exact not_test .mixedBoundary (by change 1≤G.natDegree; omega) (by change 57≤seedDegree G; omega)
      (by change G.natDegree+1≤jetDegree G; omega)
theorem helper_not_two {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2305≤h) (hi : h≤33755) {G H : Jet} (g : Irreducible G) (i : Irreducible H)
    (cop : IsRelPrime G H) (gs : 0<G.natDegree) (hs : 0<H.natDegree)
    (gu : UsesSeed G) (hu : UsesSeed H)
    (allG : ∀ Q ∈ evaluated Crt word helperBank.shape (helperCutoff h), G∣Q)
    (allH : ∀ Q ∈ evaluated Crt word helperBank.shape (helperCutoff h), H∣Q) : False := by
  have supply := crt_supply Crt word helperBank 179730 10 2 0 1 (by omega) (by omega) (by decide)
    helper_bank_checked.nodes helper_bank_checked.moment.1 helper_bank_checked.moment.2
    (helper_width lo hi) (helper_surplus .twoSlopes lo hi)
  obtain ⟨P,hP,np⟩ := helper_nonzero Crt word lo hi
  have hpc (j i : ℕ) : ((P.coeff j).coeff i).totalDegree ≤ helperBank.shape.U := by
    by_cases zero : ((P.coeff j).coeff i)=0
    · simp [zero]
    · exact (evaluated_shape Crt word hP j i zero).2.2
  exact HelperPrefix.not_two_common helperBank.shape h (cutoffCount helperBank.shape 179730 h 10)
    (by omega) (evaluated Crt word helperBank.shape) G H P g i cop gs hs gu hu np hP
    (by decide) hpc (fun _ _ _ hR => evaluated_shape Crt word hR)
    (fun W _ R hR hnR => P0_10_1.leading_bound (by omega) (by omega) Crt word helperBank.shape W R hR hnR)
    (fun _ _ _ hR j a hshift => evaluated_mono Crt word rfl rfl rfl le_rfl hshift
      (P0_10_1.evaluated_shift Crt word hR j a))
    supply allG allH
end Lower6960.Prefix6969Helper
end Z6969Source0597


end Research6970.Height2313

end ZMerged_R6970Height2313Helper
