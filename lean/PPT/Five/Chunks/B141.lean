import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
theorem frontier194 : LocalCover 1 ⟨0,1/64,7/10,49/60,5/8,15/16⟩ := coverOfChecked ⟨decode "DaXBTbBTb", by decide +kernel⟩
theorem frontier195 : LocalCover 1 ⟨1/64,1/32,7/10,91/120,5/8,15/16⟩ := coverOfChecked ⟨decode "a", by decide +kernel⟩
theorem frontier196 : LocalCover 1 ⟨1/64,3/128,91/120,63/80,5/8,25/32⟩ := coverOfChecked ⟨decode "b", by decide +kernel⟩
end PPT.Five
