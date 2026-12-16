import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
theorem frontier0 : LocalCover 1 ⟨0,1/8,0,7/15,0,5/2⟩ := coverOfChecked ⟨decode "b", by decide +kernel⟩
theorem frontier1 : LocalCover 1 ⟨0,1/16,7/15,7/10,0,5/4⟩ := coverOfChecked ⟨decode "g", by decide +kernel⟩
theorem frontier2 : LocalCover 1 ⟨0,1/32,7/10,49/60,0,5/16⟩ := coverOfChecked ⟨decode "E", by decide +kernel⟩
theorem frontier3 : LocalCover 1 ⟨0,1/64,7/10,49/60,5/16,5/8⟩ := coverOfChecked ⟨decode "DaXBTbBTb", by decide +kernel⟩
theorem frontier4 : LocalCover 1 ⟨1/64,1/32,7/10,91/120,5/16,5/8⟩ := coverOfChecked ⟨decode "a", by decide +kernel⟩
end PPT.Five
