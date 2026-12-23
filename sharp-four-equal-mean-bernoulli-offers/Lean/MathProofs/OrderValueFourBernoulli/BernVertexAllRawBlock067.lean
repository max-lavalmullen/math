import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r1110000011 : BernAllVtxCert := (.splitQ (.splitZ (.splitE (.splitP (.vertex 1995964415) (.vertex 1459093503)) .sym) (.splitE (.vertex 1459093503) .sym)) (.vertex 1995964415))
theorem AllVertexPart_r1110000011 : eq4AllCover ⟨⟨175921860444160,211106232532992⟩,⟨175921860444160,211106232532992⟩,⟨140737488355328,211106232532992⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r1110000011 _ (by decide +kernel)
#print axioms AllVertexPart_r1110000011
private def cert_AllVertexPart_r1110000100 : BernAllVtxCert := (.splitQ (.splitZ (.vertex 2147483647) (.vertex 4294967295)) (.splitZ (.vertex 1073741823) (.vertex 3221225471)))
theorem AllVertexPart_r1110000100 : eq4AllCover ⟨⟨140737488355328,175921860444160⟩,⟨140737488355328,175921860444160⟩,⟨140737488355328,211106232532992⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r1110000100 _ (by decide +kernel)
#print axioms AllVertexPart_r1110000100
end FourBernoulliIntervals
