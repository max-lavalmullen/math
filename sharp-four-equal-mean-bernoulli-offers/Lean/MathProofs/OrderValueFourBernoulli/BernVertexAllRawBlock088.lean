import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r111011111 : BernAllVtxCert := (.splitP (.splitQ (.vertex 2310929919) (.vertex 2336093695)) .sym)
theorem AllVertexPart_r111011111 : eq4AllCover ⟨⟨246290604621824,281474976710656⟩,⟨211106232532992,281474976710656⟩,⟨211106232532992,281474976710656⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r111011111 _ (by decide +kernel)
#print axioms AllVertexPart_r111011111
private def cert_AllVertexPart_r111100000 : BernAllVtxCert := (.splitP (.splitQ (.splitZ (.vertex 4294967295) .sym) (.splitZ (.vertex 3145727999) .sym)) .sym)
theorem AllVertexPart_r111100000 : eq4AllCover ⟨⟨140737488355328,175921860444160⟩,⟨140737488355328,211106232532992⟩,⟨140737488355328,211106232532992⟩,⟨140737488355328,211106232532992⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r111100000 _ (by decide +kernel)
#print axioms AllVertexPart_r111100000
private def cert_AllVertexPart_r111100001 : BernAllVtxCert := (.splitP (.splitQ (.splitZ (.vertex 4022206463) .sym) (.splitZ (.vertex 2885550079) .sym)) .sym)
theorem AllVertexPart_r111100001 : eq4AllCover ⟨⟨175921860444160,211106232532992⟩,⟨140737488355328,211106232532992⟩,⟨140737488355328,211106232532992⟩,⟨140737488355328,211106232532992⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r111100001 _ (by decide +kernel)
#print axioms AllVertexPart_r111100001
private def cert_AllVertexPart_r11110001 : BernAllVtxCert := .sym
theorem AllVertexPart_r11110001 : eq4AllCover ⟨⟨140737488355328,211106232532992⟩,⟨140737488355328,211106232532992⟩,⟨140737488355328,211106232532992⟩,⟨211106232532992,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r11110001 _ (by decide +kernel)
#print axioms AllVertexPart_r11110001
end FourBernoulliIntervals
