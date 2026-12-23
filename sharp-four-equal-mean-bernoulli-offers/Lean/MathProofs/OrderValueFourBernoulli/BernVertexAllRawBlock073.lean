import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r1110010001 : BernAllVtxCert := (.splitQ (.vertex 1425275903) (.splitZ (.vertex 1425275903) (.splitE (.splitP (.vertex 351534079) .sym) (.vertex 1559493631))))
theorem AllVertexPart_r1110010001 : eq4AllCover ⟨⟨140737488355328,175921860444160⟩,⟨246290604621824,281474976710656⟩,⟨140737488355328,211106232532992⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r1110010001 _ (by decide +kernel)
#print axioms AllVertexPart_r1110010001
private def cert_AllVertexPart_r1110010010 : BernAllVtxCert := (.splitQ (.splitZ (.splitE (.vertex 1425538047) .sym) (.splitE (.vertex 1425275903) .sym)) (.vertex 1459092479))
theorem AllVertexPart_r1110010010 : eq4AllCover ⟨⟨175921860444160,211106232532992⟩,⟨211106232532992,246290604621824⟩,⟨140737488355328,211106232532992⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r1110010010 _ (by decide +kernel)
#print axioms AllVertexPart_r1110010010
private def cert_AllVertexPart_r1110010011 : BernAllVtxCert := (.splitQ (.splitZ (.vertex 1425275903) (.splitE (.vertex 1425800191) .sym)) (.vertex 1425275903))
theorem AllVertexPart_r1110010011 : eq4AllCover ⟨⟨175921860444160,211106232532992⟩,⟨246290604621824,281474976710656⟩,⟨140737488355328,211106232532992⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r1110010011 _ (by decide +kernel)
#print axioms AllVertexPart_r1110010011
end FourBernoulliIntervals
