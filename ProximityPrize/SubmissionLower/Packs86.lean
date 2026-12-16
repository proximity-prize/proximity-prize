import ProximityPrize.SubmissionLower.Chart86_111_55
import ProximityPrize.SubmissionLower.Chart86_118_57
import ProximityPrize.SubmissionLower.Chart86_118_58
import ProximityPrize.SubmissionLower.Chart86_121_53
import ProximityPrize.SubmissionLower.Chart86_122_55
import ProximityPrize.SubmissionLower.Chart86_122_58
import ProximityPrize.SubmissionLower.Chart86_123_56
import ProximityPrize.SubmissionLower.Chart86_123_59
import ProximityPrize.SubmissionLower.Chart86_124_58
import ProximityPrize.SubmissionLower.Chart86_127_57
import ProximityPrize.SubmissionLower.Chart86_127_59
import ProximityPrize.SubmissionLower.Chart86_128_55
import ProximityPrize.SubmissionLower.Chart86_128_56
import ProximityPrize.SubmissionLower.Chart86_128_58
import ProximityPrize.SubmissionLower.Chart86_129_53
import ProximityPrize.SubmissionLower.Chart86_129_55
import ProximityPrize.SubmissionLower.Chart86_130_55
import ProximityPrize.SubmissionLower.Chart86_132_51
import ProximityPrize.SubmissionLower.Chart86_132_52
import ProximityPrize.SubmissionLower.Chart86_132_55
import ProximityPrize.SubmissionLower.Chart86_132_58
import ProximityPrize.SubmissionLower.Chart86_132_59
import ProximityPrize.SubmissionLower.Chart86_133_52
import ProximityPrize.SubmissionLower.Chart86_133_57
import ProximityPrize.SubmissionLower.Chart86_134_53
import ProximityPrize.SubmissionLower.Chart86_134_58
import ProximityPrize.SubmissionLower.Chart86_135_53
import ProximityPrize.SubmissionLower.Chart86_136_55
import ProximityPrize.SubmissionLower.Chart86_136_56
import ProximityPrize.SubmissionLower.Chart86_136_58
import ProximityPrize.SubmissionLower.Chart86_137_50
import ProximityPrize.SubmissionLower.Chart86_137_54
import ProximityPrize.SubmissionLower.Chart86_137_58
import ProximityPrize.SubmissionLower.Chart86_138_54
import ProximityPrize.SubmissionLower.Chart86_138_55
import ProximityPrize.SubmissionLower.Chart86_138_56
import ProximityPrize.SubmissionLower.Chart86_138_57
import ProximityPrize.SubmissionLower.Chart86_138_58
import ProximityPrize.SubmissionLower.Chart86_139_53
import ProximityPrize.SubmissionLower.Chart86_139_55
import ProximityPrize.SubmissionLower.Chart86_139_57
import ProximityPrize.SubmissionLower.Chart86_139_58
import ProximityPrize.SubmissionLower.Chart86_140_55
import ProximityPrize.SubmissionLower.Chart86_140_57
import ProximityPrize.SubmissionLower.Chart86_140_58
import ProximityPrize.SubmissionLower.Chart86_141_49
import ProximityPrize.SubmissionLower.Chart86_141_54
import ProximityPrize.SubmissionLower.Chart86_141_55
import ProximityPrize.SubmissionLower.Chart86_141_56
import ProximityPrize.SubmissionLower.Chart86_141_57
import ProximityPrize.SubmissionLower.Chart86_142_57
import ProximityPrize.SubmissionLower.Chart86_143_54
import ProximityPrize.SubmissionLower.Chart86_143_56
import ProximityPrize.SubmissionLower.Chart86_143_57
import ProximityPrize.SubmissionLower.Chart86_143_58
import ProximityPrize.SubmissionLower.Chart86_144_52
import ProximityPrize.SubmissionLower.Chart86_144_55
import ProximityPrize.SubmissionLower.Chart86_144_56
import ProximityPrize.SubmissionLower.Chart86_144_62
import ProximityPrize.SubmissionLower.Chart86_145_55
import ProximityPrize.SubmissionLower.Chart86_145_58
import ProximityPrize.SubmissionLower.Chart86_146_56
import ProximityPrize.SubmissionLower.Chart86_148_53
import ProximityPrize.SubmissionLower.Chart86_148_55
import ProximityPrize.SubmissionLower.Chart86_148_56
import ProximityPrize.SubmissionLower.Chart86_148_57
import ProximityPrize.SubmissionLower.Chart86_149_54
import ProximityPrize.SubmissionLower.Chart86_151_50
import ProximityPrize.SubmissionLower.Arithmetic86

set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Koala6979.Pass86
open Solve12.Packs
open Proof07 (Packing)

theorem pack (g:Tag) : Packing g.root g.vector:=by
  cases g with
  | Y111_55 => exact packY111_55
  | Y118_57 => exact packY118_57
  | Y118_58 => exact packY118_58
  | Y121_53 => exact packY121_53
  | Y122_55 => exact packY122_55
  | Y122_58 => exact packY122_58
  | Y123_56 => exact packY123_56
  | Y123_59 => exact packY123_59
  | Y124_58 => exact packY124_58
  | Y127_57 => exact packY127_57
  | Y127_59 => exact packY127_59
  | Y128_55 => exact packY128_55
  | Y128_56 => exact packY128_56
  | Y128_58 => exact packY128_58
  | Y129_53 => exact packY129_53
  | Y129_55 => exact packY129_55
  | Y130_55 => exact packY130_55
  | Y132_51 => exact packY132_51
  | Y132_52 => exact packY132_52
  | Y132_55 => exact packY132_55
  | Y132_58 => exact packY132_58
  | Y132_59 => exact packY132_59
  | Y133_52 => exact packY133_52
  | Y133_57 => exact packY133_57
  | Y134_53 => exact packY134_53
  | Y134_58 => exact packY134_58
  | Y135_53 => exact packY135_53
  | Y136_55 => exact packY136_55
  | Y136_56 => exact packY136_56
  | Y136_58 => exact packY136_58
  | Y137_50 => exact packY137_50
  | Y137_54 => exact packY137_54
  | Y137_58 => exact packY137_58
  | Y138_54 => exact packY138_54
  | Y138_55 => exact packY138_55
  | Y138_56 => exact packY138_56
  | Y138_57 => exact packY138_57
  | Y138_58 => exact packY138_58
  | Y139_53 => exact packY139_53
  | Y139_55 => exact packY139_55
  | Y139_57 => exact packY139_57
  | Y139_58 => exact packY139_58
  | Y140_55 => exact packY140_55
  | Y140_57 => exact packY140_57
  | Y140_58 => exact packY140_58
  | Y141_49 => exact packY141_49
  | Y141_54 => exact packY141_54
  | Y141_55 => exact packY141_55
  | Y141_56 => exact packY141_56
  | Y141_57 => exact packY141_57
  | Y142_57 => exact packY142_57
  | Y143_54 => exact packY143_54
  | Y143_56 => exact packY143_56
  | Y143_57 => exact packY143_57
  | Y143_58 => exact packY143_58
  | Y144_52 => exact packY144_52
  | Y144_55 => exact packY144_55
  | Y144_56 => exact packY144_56
  | Y144_62 => exact packY144_62
  | Y145_55 => exact packY145_55
  | Y145_58 => exact packY145_58
  | Y146_56 => exact packY146_56
  | Y148_53 => exact packY148_53
  | Y148_55 => exact packY148_55
  | Y148_56 => exact packY148_56
  | Y148_57 => exact packY148_57
  | Y149_54 => exact packY149_54
  | Y151_50 => exact packY151_50

theorem valid (g:Tag) : g.root.b<K1.p ∧ g.root.t<K1.p:=by
  cases g <;> decide +kernel
end Koala6979.Pass86
