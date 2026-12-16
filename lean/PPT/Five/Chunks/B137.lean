import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
theorem frontier180 : LocalCover 1 ⟨9/512,5/256,49/60,133/160,35/64,75/128⟩ := coverOfChecked ⟨decode "DXBDXaaaDaaBbaa", by decide +kernel⟩
theorem frontier181 : LocalCover 1 ⟨1/64,5/256,49/60,133/160,75/128,5/8⟩ := coverOfChecked ⟨decode "BDXBDbaaaaDaE", by decide +kernel⟩
theorem frontier182 : LocalCover 1 ⟨1/64,5/256,133/160,203/240,35/64,5/8⟩ := coverOfChecked ⟨decode "XBaEE", by decide +kernel⟩
theorem frontier183 : LocalCover 1 ⟨5/256,3/128,49/60,203/240,35/64,5/8⟩ := coverOfChecked ⟨decode "DXBDXaaEaEE", by decide +kernel⟩
theorem frontier184 : LocalCover 1 ⟨1/64,3/128,203/240,7/8,15/32,5/8⟩ := coverOfChecked ⟨decode "XBDaEEE", by decide +kernel⟩
end PPT.Five
