import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r0100100 : BernAllVtxCert := (.splitZ (.vertex 1459092479) (.splitE (.vertex 1426062335) .sym))
theorem AllVertexPart_r0100100 : eq4AllCover ⟨⟨70368744177664,140737488355328⟩,⟨140737488355328,211106232532992⟩,⟨0,70368744177664⟩,⟨0,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0100100 _ (by decide +kernel)
#print axioms AllVertexPart_r0100100
private def cert_AllVertexPart_r01001010 : BernAllVtxCert := (.splitE (.splitP (.vertex 1459093503) (.vertex 1459092479)) (.splitP (.vertex 1995964415) (.vertex 1459092479)))
theorem AllVertexPart_r01001010 : eq4AllCover ⟨⟨70368744177664,140737488355328⟩,⟨140737488355328,211106232532992⟩,⟨70368744177664,140737488355328⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01001010 _ (by decide +kernel)
#print axioms AllVertexPart_r01001010
private def cert_AllVertexPart_r010010110 : BernAllVtxCert := (.splitP (.splitQ (.vertex 1593835519) (.splitZ (.vertex 1459093503) (.vertex 1610612735))) (.vertex 1576795135))
theorem AllVertexPart_r010010110 : eq4AllCover ⟨⟨70368744177664,105553116266496⟩,⟨140737488355328,211106232532992⟩,⟨70368744177664,140737488355328⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r010010110 _ (by decide +kernel)
#print axioms AllVertexPart_r010010110
end FourBernoulliIntervals
