import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r0100000 : BernAllVtxCert := (.splitZ (.vertex 1459092479) (.splitE (.splitP (.vertex 1459092479) (.vertex 1559493631)) (.vertex 1426062335)))
theorem AllVertexPart_r0100000 : eq4AllCover ⟨⟨0,70368744177664⟩,⟨140737488355328,211106232532992⟩,⟨0,70368744177664⟩,⟨0,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0100000 _ (by decide +kernel)
#print axioms AllVertexPart_r0100000
private def cert_AllVertexPart_r0100001 : BernAllVtxCert := (.splitZ (.vertex 1459092479) (.splitE (.splitP (.splitQ (.vertex 1593310207) (.splitZ (.vertex 1459093503) (.vertex 1610612735))) (.vertex 1559493631)) (.splitP (.vertex 1593311231) (.vertex 1560017919))))
theorem AllVertexPart_r0100001 : eq4AllCover ⟨⟨0,70368744177664⟩,⟨140737488355328,211106232532992⟩,⟨70368744177664,140737488355328⟩,⟨0,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0100001 _ (by decide +kernel)
#print axioms AllVertexPart_r0100001
private def cert_AllVertexPart_r010001 : BernAllVtxCert := (.splitQ (.splitZ (.vertex 1425275903) (.vertex 1560017919)) (.splitZ (.vertex 1425275903) (.vertex 1560017919)))
theorem AllVertexPart_r010001 : eq4AllCover ⟨⟨0,70368744177664⟩,⟨211106232532992,281474976710656⟩,⟨0,140737488355328⟩,⟨0,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r010001 _ (by decide +kernel)
#print axioms AllVertexPart_r010001
end FourBernoulliIntervals
